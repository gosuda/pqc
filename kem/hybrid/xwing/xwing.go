package xwing

import (
	"crypto"
	"crypto/ecdh"
	"crypto/fips140"
	"crypto/rand"
	"crypto/sha3"
	"crypto/subtle"
	"sync"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/entropy"
	"gosuda.org/pqc/internal/keccak"
	"gosuda.org/pqc/internal/secretmem"
	"gosuda.org/pqc/internal/slicealias"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/kem/mlkem"
	"gosuda.org/pqc/rng"
)

const (
	// SeedSize is the 32-byte X-Wing master private key seed length.
	SeedSize = 32
	// PublicKeySize is the X-Wing encapsulation key length (1184B ML-KEM-768 || 32B X25519).
	PublicKeySize = mlkem.MLKEM768PublicKeySize + 32
	// CiphertextSize is the X-Wing ciphertext length (1088B ML-KEM-768 || 32B X25519).
	CiphertextSize = mlkem.MLKEM768CiphertextSize + 32
	// SharedKeySize is the X-Wing combined shared secret length in bytes.
	SharedKeySize = 32
	// EncapsulationSeedSize is the deterministic encapsulation randomness length (32B ML-KEM || 32B X25519).
	EncapsulationSeedSize = 64
)

func combineSharedSecret(ssPQ, ssX, ctX, pkX []byte) ([SharedKeySize]byte, bool) {
	var inBuf [xwingCoreCombinerInputSize]byte
	if !buildXWingCombinerInputCore(&inBuf, xwingCombinerArgs{SSPQ: ssPQ, SSX: ssX, CTX: ctX, PKX: pkX}) {
		subtleext.ClearBytes(inBuf[:])
		return [SharedKeySize]byte{}, false
	}
	var out [SharedKeySize]byte
	if fips140.Enabled() {
		h := sha3.New256()
		_, _ = h.Write(inBuf[:])
		h.Sum(out[:0])
		subtleext.ClearBytes(inBuf[:])
		return out, true
	}
	s := keccak.NewSHA3256()
	s.Write(inBuf[:])
	s.Read(out[:])
	s.Zeroize()
	subtleext.ClearBytes(inBuf[:])
	return out, true
}

// PublicKey is an immutable X-Wing (MLKEM768-X25519) encapsulation key.
type PublicKey struct {
	pq  *mlkem.PublicKey
	x   *ecdh.PublicKey
	raw [PublicKeySize]byte
	ok  bool
}

// ImportPublicKey validates and copies a 1216-byte X-Wing encapsulation key.
// It rejects low-order X25519 public keys.
func ImportPublicKey(b []byte) (*PublicKey, error) {
	if err := executionPolicy(); err != nil {
		return nil, err
	}
	if !validXWingPKLenCore(len(b)) {
		return nil, pqc.ErrInvalidKey
	}
	pq, err := mlkem.MLKEM768().ImportPublicKey(b[:mlkem.MLKEM768PublicKeySize])
	if err != nil {
		return nil, pqc.ErrInvalidKey
	}
	xPub, err := ecdh.X25519().NewPublicKey(b[mlkem.MLKEM768PublicKeySize:])
	if err != nil {
		return nil, pqc.ErrInvalidKey
	}
	if !validateX25519NonLowOrder(xPub) {
		return nil, pqc.ErrInvalidKey
	}
	pk := &PublicKey{pq: pq, x: xPub, ok: true}
	copy(pk.raw[:], b)
	return pk, nil
}

func validateX25519NonLowOrder(pub *ecdh.PublicKey) bool {
	var probeBytes [32]byte
	probeBytes[0] = 9
	probe, err := ecdh.X25519().NewPrivateKey(probeBytes[:])
	if err != nil {
		return false
	}
	ss, err := probe.ECDH(pub)
	if err != nil {
		return false
	}
	subtleext.ClearBytes(ss)
	return true
}

// ExportRaw returns a fresh copy of the 1216-byte X-Wing encapsulation key.
func (pk *PublicKey) ExportRaw() ([]byte, error) {
	if pk == nil || !pk.ok {
		return nil, pqc.ErrInvalidKey
	}
	return append([]byte(nil), pk.raw[:]...), nil
}

// Equal reports whether pk and x represent the same X-Wing public key.
func (pk *PublicKey) Equal(x crypto.PublicKey) bool {
	other, ok := x.(*PublicKey)
	if !ok || pk == nil || other == nil || !pk.ok || !other.ok {
		return false
	}
	return subtle.ConstantTimeCompare(pk.raw[:], other.raw[:]) == 1
}

// Encapsulate generates a combined X-Wing shared secret and ciphertext.
func (pk *PublicKey) Encapsulate() (sharedKey, ciphertext []byte, err error) {
	if pk == nil || !pk.ok {
		return nil, nil, pqc.ErrInvalidKey
	}
	if err := executionPolicy(); err != nil {
		return nil, nil, err
	}
	ss := make([]byte, SharedKeySize)
	ct := make([]byte, CiphertextSize)
	dst := encapResult{ss, ct}
	if err := encapsulateDefault(dst, pk.pq, pk.x, pk.raw[mlkem.MLKEM768PublicKeySize:]); err != nil {
		return nil, nil, err
	}
	return ss, ct, nil
}

// EncapsulateWithRNG draws the 32-byte X25519 ephemeral seed first, then the
// ML-KEM encapsulation randomness. Neither draw falls back to crypto/rand.
func (pk *PublicKey) EncapsulateWithRNG(provider rng.Provider) (sharedKey, ciphertext []byte, err error) {
	if err := entropy.Validate(provider); err != nil {
		return nil, nil, err
	}
	if pk == nil || !pk.ok {
		return nil, nil, pqc.ErrInvalidKey
	}
	if pk.pq.Support(pqc.OpEncapsulate).Backend != pqc.BackendLocal {
		return nil, nil, pqc.ErrUnsupportedSuite
	}
	var seed [32]byte
	defer subtleext.Clear32(&seed)
	if err := entropy.Fill(provider, seed[:]); err != nil {
		return nil, nil, err
	}
	ephX, err := ecdh.X25519().NewPrivateKey(seed[:])
	if err != nil {
		return nil, nil, err
	}
	ssPQ, ctPQ, err := pk.pq.EncapsulateWithRNG(provider)
	if err != nil {
		return nil, nil, err
	}
	defer subtleext.ClearBytes(ssPQ)
	ss := make([]byte, SharedKeySize)
	ct := make([]byte, CiphertextSize)
	if err := finishEncapsulation(encapResult{ss, ct}, encapResult{ssPQ, ctPQ}, ephX, pk.recipient()); err != nil {
		return nil, nil, err
	}
	return ss, ct, nil
}

func validateEncapInputs(sharedKey, ciphertext []byte) error {
	if !validateXWingEncapOutLensCore(len(sharedKey), len(ciphertext)) {
		return pqc.ErrShortBuffer
	}
	if slicealias.AnyOverlap(sharedKey, ciphertext) {
		return pqc.ErrInvalidInput
	}
	return nil
}

// EncapsulateTo writes the X-Wing shared secret and ciphertext into caller-supplied exact-length buffers.
func (pk *PublicKey) EncapsulateTo(sharedKey, ciphertext []byte) error {
	if pk == nil || !pk.ok {
		return pqc.ErrInvalidKey
	}
	if err := executionPolicy(); err != nil {
		return err
	}
	if err := validateEncapInputs(sharedKey, ciphertext); err != nil {
		return err
	}
	return encapsulateDefault(encapResult{sharedKey, ciphertext}, pk.pq, pk.x, pk.raw[mlkem.MLKEM768PublicKeySize:])
}

func encapsulateDefault(out encapResult, pq *mlkem.PublicKey, x *ecdh.PublicKey, raw []byte) error {
	ephX, err := ecdh.X25519().GenerateKey(rand.Reader)
	if err != nil {
		return pqc.ErrInvalidKey
	}
	var ssPQ [mlkem.SharedKeySize]byte
	defer subtleext.Clear32(&ssPQ)
	var ctPQ [mlkem.MLKEM768CiphertextSize]byte
	if err := pq.EncapsulateTo(ssPQ[:], ctPQ[:]); err != nil {
		return err
	}
	return finishEncapsulation(out, encapResult{ssPQ[:], ctPQ[:]}, ephX, xwingRecipient{x, raw})
}

type encapResult struct{ ss, ct []byte }

type xwingRecipient struct {
	x   *ecdh.PublicKey
	raw []byte
}

func (pk *PublicKey) recipient() xwingRecipient {
	return xwingRecipient{pk.x, pk.raw[mlkem.MLKEM768PublicKeySize:]}
}

func finishEncapsulation(out, pq encapResult, ephX *ecdh.PrivateKey, peer xwingRecipient) error {
	ssX, err := ephX.ECDH(peer.x)
	if err != nil {
		return pqc.ErrInvalidKey
	}
	defer subtleext.ClearBytes(ssX)
	if !combineAndPack(out, pq, encapResult{ssX, ephX.PublicKey().Bytes()}, peer.raw) {
		return pqc.ErrInvalidKey
	}
	return nil
}

func combineAndPack(out, pq, x encapResult, peerX []byte) bool {
	var ss [SharedKeySize]byte
	defer subtleext.Clear32(&ss)
	var combineOK bool
	secretmem.Do(func() {
		ss, combineOK = combineSharedSecret(pq.ss, x.ss, x.ct, peerX)
	})
	var packed [CiphertextSize]byte
	if !combineOK || !packXWingCiphertextCore(&packed, pq.ct, x.ct) {
		return false
	}
	copy(out.ct, packed[:])
	copy(out.ss, ss[:])
	return true
}

// PrivateKey is an X-Wing (MLKEM768-X25519) decapsulation key.
type PrivateKey struct {
	mu sync.RWMutex
	// +checklocks:mu
	destroyed bool
	// +checklocks:mu
	seed [SeedSize]byte
	// +checklocks:mu
	pq *mlkem.PrivateKey
	// +checklocks:mu
	x   *ecdh.PrivateKey
	pub *PublicKey // zeroize:public
}

// GenerateKey generates a fresh random X-Wing private key.
func GenerateKey() (*PrivateKey, error) {
	if err := executionPolicy(); err != nil {
		return nil, err
	}
	var seed [SeedSize]byte
	_, _ = rand.Read(seed[:])
	defer subtleext.Clear32(&seed)
	return ImportSeed(seed[:])
}

// GenerateKeyWithRNG generates a fresh X-Wing private key using provider.
// In strict mode provider refusal takes precedence over suite availability.
func GenerateKeyWithRNG(provider rng.Provider) (*PrivateKey, error) {
	if s := Support(pqc.OpGenerateKey); !s.Allowed {
		if err := entropy.Validate(provider); err != nil {
			return nil, err
		}
		return nil, s.Reason
	}
	var seed [SeedSize]byte
	defer subtleext.Clear32(&seed)
	if err := entropy.Fill(provider, seed[:]); err != nil {
		return nil, err
	}
	return ImportSeed(seed[:])
}

// ImportSeed derives an X-Wing private key from a 32-byte master seed.
func ImportSeed(seed []byte) (*PrivateKey, error) {
	if err := executionPolicy(); err != nil {
		return nil, err
	}
	if !validXWingSeedLenCore(len(seed)) {
		return nil, pqc.ErrInvalidKey
	}
	var expanded [xwingCoreExpandedSeedSize]byte
	if fips140.Enabled() {
		sx := sha3.NewSHAKE256()
		_, _ = sx.Write(seed)
		_, _ = sx.Read(expanded[:])
	} else {
		secretmem.Do(func() {
			xof := keccak.NewSHAKE256()
			xof.Write(seed)
			xof.Read(expanded[:])
			xof.Zeroize()
		})
	}
	defer subtleext.ClearBytes(expanded[:])

	var pqSeed [xwingCorePQSeedSize]byte
	var xSeed [xwingCoreX25519Size]byte
	splitXWingExpandedSeedCore(&pqSeed, &xSeed, &expanded)
	defer subtleext.ClearBytes(pqSeed[:])
	defer subtleext.Clear32(&xSeed)

	pq, err := mlkem.MLKEM768().ImportSeed(pqSeed[:])
	if err != nil {
		return nil, pqc.ErrInvalidKey
	}
	xPriv, err := ecdh.X25519().NewPrivateKey(xSeed[:])
	if err != nil {
		pq.Destroy()
		return nil, pqc.ErrInvalidKey
	}
	var rawPK [PublicKeySize]byte
	pqRaw, err := pq.PublicKey().ExportRaw()
	if err != nil || !packXWingPublicKeyCore(&rawPK, pqRaw, xPriv.PublicKey().Bytes()) {
		pq.Destroy()
		return nil, pqc.ErrInvalidKey
	}
	pub := &PublicKey{pq: pq.PublicKey(), x: xPriv.PublicKey(), raw: rawPK, ok: true}

	var seedBuf [SeedSize]byte
	copy(seedBuf[:], seed)
	sk := &PrivateKey{seed: seedBuf, pq: pq, x: xPriv, pub: pub}
	subtleext.Clear32(&seedBuf)
	return sk, nil
}

// PublicKey returns the immutable X-Wing public key.
func (sk *PrivateKey) PublicKey() *PublicKey {
	if sk == nil {
		return nil
	}
	return sk.pub
}

// +checklocksread:sk.mu
func (sk *PrivateKey) isInitLocked() bool {
	return sk.pq != nil && sk.x != nil && sk.pub != nil
}

// ExportSeed returns a fresh copy of the 32-byte X-Wing master seed.
func (sk *PrivateKey) ExportSeed() ([]byte, error) {
	out := make([]byte, SeedSize)
	if err := sk.seedTo(out); err != nil {
		return nil, err
	}
	return out, nil
}

func (sk *PrivateKey) seedTo(dst []byte) error {
	if sk == nil {
		return pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed {
		return pqc.ErrKeyDestroyed
	}
	if !sk.isInitLocked() {
		return pqc.ErrInvalidKey
	}
	copy(dst, sk.seed[:])
	return nil
}

// Decapsulate derives the combined 32-byte shared secret from ciphertext.
// Returns ErrInvalidCiphertext on ciphertext length mismatch or invalid/low-order X25519 ciphertext point.
func (sk *PrivateKey) Decapsulate(ciphertext []byte) ([]byte, error) {
	var ss [SharedKeySize]byte
	if err := sk.DecapsulateTo(ss[:], ciphertext); err != nil {
		return nil, err
	}
	out := make([]byte, SharedKeySize)
	copy(out, ss[:])
	subtleext.Clear32(&ss)
	return out, nil
}

// DecapsulateTo writes the decapsulated 32-byte shared secret into sharedKey (aliasing-safe).
// Returns ErrInvalidCiphertext on ciphertext length mismatch or invalid/low-order X25519 ciphertext point.
func (sk *PrivateKey) DecapsulateTo(sharedKey, ciphertext []byte) error {
	if sk == nil {
		return pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if err := sk.checkDecapPrecondLocked(sharedKey, ciphertext); err != nil {
		return err
	}
	return sk.decapsLocked(sharedKey, ciphertext)
}

// +checklocksread:sk.mu
func (sk *PrivateKey) checkDecapPrecondLocked(sharedKey, ciphertext []byte) error {
	if sk.destroyed {
		return pqc.ErrKeyDestroyed
	}
	if !sk.isInitLocked() {
		return pqc.ErrInvalidKey
	}
	if err := executionPolicy(); err != nil {
		return err
	}
	ssOK, ctOK := validateXWingDecapLensCore(len(sharedKey), len(ciphertext))
	if !ssOK {
		return pqc.ErrShortBuffer
	}
	if !ctOK {
		return pqc.ErrInvalidCiphertext
	}
	return nil
}

// +checklocksread:sk.mu
func (sk *PrivateKey) decapsLocked(sharedKey, ciphertext []byte) error {
	if len(ciphertext) != CiphertextSize {
		return pqc.ErrInvalidCiphertext
	}
	ctPQ := ciphertext[:mlkem.MLKEM768CiphertextSize]
	ctX := ciphertext[mlkem.MLKEM768CiphertextSize:]
	var ssPQ [mlkem.SharedKeySize]byte
	if err := sk.pq.DecapsulateTo(ssPQ[:], ctPQ); err != nil {
		subtleext.Clear32(&ssPQ)
		return pqc.ErrInvalidCiphertext
	}
	peerX, err := ecdh.X25519().NewPublicKey(ctX)
	if err != nil {
		subtleext.Clear32(&ssPQ)
		return pqc.ErrInvalidCiphertext
	}
	ssX, err := sk.x.ECDH(peerX)
	if err != nil {
		subtleext.Clear32(&ssPQ)
		return pqc.ErrInvalidCiphertext
	}
	var ss [SharedKeySize]byte
	var combineOK bool
	pkX := sk.pub.raw[mlkem.MLKEM768PublicKeySize:]
	secretmem.Do(func() {
		ss, combineOK = combineSharedSecret(ssPQ[:], ssX, ctX, pkX)
		subtleext.Clear32(&ssPQ)
		subtleext.ClearBytes(ssX)
	})
	if !combineOK {
		subtleext.Clear32(&ss)
		return pqc.ErrInvalidCiphertext
	}
	copy(sharedKey, ss[:])
	subtleext.Clear32(&ss)
	return nil
}

// Destroy wipes private key material and marks sk unusable. Repeated calls are idempotent.
//
//go:noinline
func (sk *PrivateKey) Destroy() {
	if sk == nil {
		return
	}
	sk.mu.Lock()
	defer sk.mu.Unlock()
	if sk.destroyed || !sk.isInitLocked() {
		return
	}
	subtleext.Clear32(&sk.seed)
	if sk.pq != nil {
		sk.pq.Destroy()
	}
	sk.pq = nil
	sk.x = nil
	sk.destroyed = true
}

// Equal compares two X-Wing private keys in constant time without lock-order deadlocks.
func (sk *PrivateKey) Equal(x crypto.PrivateKey) bool {
	other, ok := x.(*PrivateKey)
	if !ok || sk == nil || other == nil {
		return false
	}
	if sk == other {
		return sk.isAlive()
	}
	var a, b [SeedSize]byte
	okA := sk.copySeedSnapshot(&a)
	okB := other.copySeedSnapshot(&b)
	eq := okA && okB && subtleext.Equal32(&a, &b) == 1
	subtleext.Clear32(&a)
	subtleext.Clear32(&b)
	return eq
}

func (sk *PrivateKey) isAlive() bool {
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	return !sk.destroyed && sk.isInitLocked()
}

func (sk *PrivateKey) copySeedSnapshot(dst *[SeedSize]byte) bool {
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed || !sk.isInitLocked() {
		return false
	}
	*dst = sk.seed
	return true
}
