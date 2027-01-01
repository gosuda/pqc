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
	"gosuda.org/pqc/internal/keccak"
	"gosuda.org/pqc/internal/secretmem"
	"gosuda.org/pqc/internal/slicealias"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/kem/mlkem"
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

// PublicKey is an immutable X-Wing (MLKEM768-X25519) encapsulation key implementing crypto.Encapsulator.
type PublicKey struct {
	pq  *mlkem.PublicKey
	x   *ecdh.PublicKey
	raw [PublicKeySize]byte
	ok  bool
}

// NewPublicKey parses and validates a 1216-byte X-Wing encapsulation key,
// rejecting Curve25519 low-order points so Encapsulate never fails or panics on accepted keys.
func NewPublicKey(b []byte) (*PublicKey, error) {
	if fips140.Enforced() {
		return nil, pqc.ErrUnsupportedSuite
	}
	if !validXWingPKLenCore(len(b)) {
		return nil, pqc.ErrInvalidKey
	}
	pq, err := mlkem.NewPublicKey(mlkem.MLKEM768(), b[:mlkem.MLKEM768PublicKeySize])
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

// Bytes returns a fresh copy of the 1216-byte X-Wing encapsulation key.
func (pk *PublicKey) Bytes() []byte {
	if pk == nil || !pk.ok {
		return nil
	}
	out := make([]byte, PublicKeySize)
	copy(out, pk.raw[:])
	return out
}

// Equal reports whether pk and x represent the same X-Wing public key.
func (pk *PublicKey) Equal(x crypto.PublicKey) bool {
	other, ok := x.(*PublicKey)
	if !ok || pk == nil || other == nil || !pk.ok || !other.ok {
		return false
	}
	return subtle.ConstantTimeCompare(pk.raw[:], other.raw[:]) == 1
}

// Encapsulate generates a combined X-Wing shared secret and ciphertext, implementing crypto.Encapsulator.
//
// nopanic:allow-stdlib-encapsulator
func (pk *PublicKey) Encapsulate() (sharedKey, ciphertext []byte) {
	if pk == nil || !pk.ok {
		panic("pqc: uninitialized public key")
	}
	sharedKey = make([]byte, SharedKeySize)
	ciphertext = make([]byte, CiphertextSize)
	if err := pk.EncapsulateTo(sharedKey, ciphertext); err != nil {
		panic("pqc: xwing encapsulation failed: " + err.Error())
	}
	return sharedKey, ciphertext
}

func (pk *PublicKey) validateEncapInputs(sharedKey, ciphertext []byte) error {
	if pk == nil || !pk.ok {
		return pqc.ErrInvalidKey
	}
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
	if err := pk.validateEncapInputs(sharedKey, ciphertext); err != nil {
		return err
	}
	ephX, err := ecdh.X25519().GenerateKey(rand.Reader)
	if err != nil {
		return pqc.ErrInvalidKey
	}
	ssX, err := ephX.ECDH(pk.x)
	if err != nil {
		return pqc.ErrInvalidKey
	}
	ctX := ephX.PublicKey().Bytes()
	var ssPQ [mlkem.SharedKeySize]byte
	var ctPQ [mlkem.MLKEM768CiphertextSize]byte
	if err := pk.pq.EncapsulateTo(ssPQ[:], ctPQ[:]); err != nil {
		subtleext.ClearBytes(ssX)
		return err
	}

	var ss [SharedKeySize]byte
	var ctBuf [CiphertextSize]byte
	var combineOK bool
	secretmem.Do(func() {
		ss, combineOK = combineSharedSecret(ssPQ[:], ssX, ctX, pk.raw[mlkem.MLKEM768PublicKeySize:])
		subtleext.Clear32(&ssPQ)
		subtleext.ClearBytes(ssX)
	})
	if !combineOK || !packXWingCiphertextCore(&ctBuf, ctPQ[:], ctX) {
		subtleext.Clear32(&ss)
		return pqc.ErrInvalidKey
	}
	copy(sharedKey, ss[:])
	copy(ciphertext, ctBuf[:])
	subtleext.Clear32(&ss)
	return nil
}

// PrivateKey is an X-Wing (MLKEM768-X25519) decapsulation key implementing crypto.Decapsulator.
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
	if fips140.Enforced() {
		return nil, pqc.ErrUnsupportedSuite
	}
	var seed [SeedSize]byte
	_, _ = rand.Read(seed[:])
	sk, err := NewPrivateKey(seed[:])
	subtleext.Clear32(&seed)
	return sk, err
}

// NewPrivateKey derives an X-Wing private key from a 32-byte master seed per draft-connolly-cfrg-xwing-kem-11.
func NewPrivateKey(seed []byte) (*PrivateKey, error) {
	if fips140.Enforced() {
		return nil, pqc.ErrUnsupportedSuite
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

	pq, err := mlkem.NewPrivateKey(mlkem.MLKEM768(), pqSeed[:])
	if err != nil {
		return nil, pqc.ErrInvalidKey
	}
	xPriv, err := ecdh.X25519().NewPrivateKey(xSeed[:])
	if err != nil {
		pq.Destroy()
		return nil, pqc.ErrInvalidKey
	}
	var rawPK [PublicKeySize]byte
	if !packXWingPublicKeyCore(&rawPK, pq.PublicKey().Bytes(), xPriv.PublicKey().Bytes()) {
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

// Encapsulator implements crypto.Decapsulator.
func (sk *PrivateKey) Encapsulator() crypto.Encapsulator {
	pk := sk.PublicKey()
	if pk == nil {
		return nil
	}
	return pk
}

// +checklocksread:sk.mu
func (sk *PrivateKey) isInitLocked() bool {
	return sk.pq != nil && sk.x != nil && sk.pub != nil
}

// Seed returns a fresh copy of the 32-byte X-Wing master seed.
func (sk *PrivateKey) Seed() ([]byte, error) {
	out := make([]byte, SeedSize)
	if err := sk.SeedTo(out); err != nil {
		return nil, err
	}
	return out, nil
}

// SeedTo writes the 32-byte X-Wing master seed into dst without allocating.
func (sk *PrivateKey) SeedTo(dst []byte) error {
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
	if !validXWingSeedLenCore(len(dst)) {
		return pqc.ErrShortBuffer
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
