// Package openssh implements the OpenSSH wire-compatible hybrid key exchange
// sntrup761x25519-sha512 (draft-ietf-sshm-ntruprime-ssh).
//
// Security model: sntrup761x25519-sha512 is a key encapsulation mechanism for
// OpenSSH interoperability, not a public-key encryption scheme. Encapsulate only
// encapsulates fresh internal uniform randomness and must never wrap arbitrary user
// bytes. Decapsulation uses mixed rejection (explicit X25519 rejection, implicit
// sntrup761 rejection). Per the OpenSSH wire specification, the combiner computes
// SHA-512(ss_sntrup761 || ss_x25519) without binding pk or ct, so it does not
// provide MAL-BIND-K-CT. Prefer gosuda.org/pqc/suites for new protocols.
package openssh

import (
	"crypto"
	"crypto/ecdh"
	"crypto/rand"
	"crypto/sha512"
	"crypto/subtle"
	"sync"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/entropy"
	"gosuda.org/pqc/internal/keccak"
	"gosuda.org/pqc/internal/secretmem"
	"gosuda.org/pqc/internal/slicealias"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/kem/sntrup"
	"gosuda.org/pqc/rng"
)

const (
	// PublicKeySize is sntrup761 PK (1158B) || X25519 PK (32B) = 1190B.
	PublicKeySize = 1158 + 32
	// CiphertextSize is sntrup761 CT (1039B) || X25519 EPK (32B) = 1071B.
	CiphertextSize = 1039 + 32
	// SharedKeySize is the 64-byte SHA-512 combined secret.
	SharedKeySize = 64
	// SeedSize is the 32-byte deterministic seed length.
	SeedSize = 32
	// EncapsSeedSize is the 64-byte deterministic encapsulation seed (32B sntrup + 32B X25519).
	EncapsSeedSize = 64

	sntrupPKSize = 1158
	sntrupCTSize = 1039
	x25519Size   = 32

	skgenDomain = "gosuda.pqc.openssh.sntrup761x25519.skgen.v1"
)

// PublicKey is an immutable sntrup761x25519-sha512 public key.
type PublicKey struct {
	pq  *sntrup.PublicKey
	x25 *ecdh.PublicKey
	raw [PublicKeySize]byte
	ok  bool
}

func validateX25519PublicKey(pub *ecdh.PublicKey) error {
	var probe [x25519Size]byte
	probe[0] = 8
	sk, err := ecdh.X25519().NewPrivateKey(probe[:])
	if err != nil {
		return pqc.ErrInvalidKey
	}
	ss, err := sk.ECDH(pub)
	if err != nil {
		return pqc.ErrInvalidKey
	}
	subtleext.ClearBytes(ss)
	return nil
}

// ImportPublicKey validates and copies a 1190-byte sntrup761x25519-sha512 public key.
// It rejects low-order X25519 public keys.
func ImportPublicKey(encoding []byte) (*PublicKey, error) {
	if err := executionPolicy(); err != nil {
		return nil, err
	}
	if !validOpenSSHPKLenCore(len(encoding)) {
		return nil, pqc.ErrInvalidKey
	}
	var pqRaw [opensshCoreSNTRUPPKSize]byte
	var xRaw [opensshCoreX25519Size]byte
	if !splitOpenSSHPublicKeyCore(&pqRaw, &xRaw, encoding) {
		return nil, pqc.ErrInvalidKey
	}
	pq, err := sntrup.SNTRUP761().ImportPublicKey(pqRaw[:])
	if err != nil {
		return nil, pqc.ErrInvalidKey
	}
	x25, err := ecdh.X25519().NewPublicKey(xRaw[:])
	if err != nil || validateX25519PublicKey(x25) != nil {
		return nil, pqc.ErrInvalidKey
	}
	pk := &PublicKey{pq: pq, x25: x25, ok: true}
	copy(pk.raw[:], encoding)
	return pk, nil
}

// ExportRaw returns a fresh copy of the 1190-byte public key.
func (pk *PublicKey) ExportRaw() ([]byte, error) {
	if pk == nil || !pk.ok {
		return nil, pqc.ErrInvalidKey
	}
	return append([]byte(nil), pk.raw[:]...), nil
}

// Equal reports whether pk and x represent the same public key.
func (pk *PublicKey) Equal(x crypto.PublicKey) bool {
	other, ok := x.(*PublicKey)
	if !ok || pk == nil || other == nil || !pk.ok || !other.ok {
		return false
	}
	return subtle.ConstantTimeCompare(pk.raw[:], other.raw[:]) == 1
}

// Encapsulate generates a fresh shared secret and ciphertext.
func (pk *PublicKey) Encapsulate() (sharedKey, ciphertext []byte, err error) {
	if pk == nil || !pk.ok {
		return nil, nil, pqc.ErrInvalidKey
	}
	if err := executionPolicy(); err != nil {
		return nil, nil, err
	}
	ss := make([]byte, SharedKeySize)
	ct := make([]byte, CiphertextSize)
	if err := encapsulateDefault(encapResult{ss, ct}, pk.pq, pk.x25); err != nil {
		return nil, nil, err
	}
	return ss, ct, nil
}

// EncapsulateWithRNG uses only provider for both encapsulation components.
func (pk *PublicKey) EncapsulateWithRNG(provider rng.Provider) (sharedKey, ciphertext []byte, err error) {
	if err := entropy.Validate(provider); err != nil {
		return nil, nil, err
	}
	if pk == nil || !pk.ok {
		return nil, nil, pqc.ErrInvalidKey
	}
	var seed [x25519Size]byte
	defer subtleext.Clear32(&seed)
	if err := entropy.Fill(provider, seed[:]); err != nil {
		return nil, nil, err
	}
	ephSK, err := ecdh.X25519().NewPrivateKey(seed[:])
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
	if err := finishEncapsulation(encapResult{ss, ct}, encapResult{ssPQ, ctPQ}, ephSK, pk.x25); err != nil {
		return nil, nil, err
	}
	return ss, ct, nil
}

func validateEncapInputs(sharedKey, ciphertext []byte) error {
	if !validateOpenSSHEncapOutLensCore(len(sharedKey), len(ciphertext)) {
		return pqc.ErrShortBuffer
	}
	if slicealias.AnyOverlap(sharedKey, ciphertext) {
		return pqc.ErrInvalidInput
	}
	return nil
}

// EncapsulateTo writes the 64-byte shared secret and 1071-byte ciphertext into exact-length buffers.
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
	return encapsulateDefault(encapResult{sharedKey, ciphertext}, pk.pq, pk.x25)
}

func encapsulateDefault(out encapResult, pq *sntrup.PublicKey, peer *ecdh.PublicKey) error {
	var ephSeed [x25519Size]byte
	_, _ = rand.Read(ephSeed[:])
	defer subtleext.Clear32(&ephSeed)

	ephSK, err := ecdh.X25519().NewPrivateKey(ephSeed[:])
	if err != nil {
		return err
	}
	var pqSS [sntrup.SharedKeySize]byte
	defer subtleext.Clear32(&pqSS)
	var pqCT [opensshCoreSNTRUPCTSize]byte
	if err := pq.EncapsulateTo(pqSS[:], pqCT[:]); err != nil {
		return err
	}
	return finishEncapsulation(out, encapResult{pqSS[:], pqCT[:]}, ephSK, peer)
}

type encapResult struct{ ss, ct []byte }

func finishEncapsulation(out, pq encapResult, ephSK *ecdh.PrivateKey, peer *ecdh.PublicKey) error {
	xSS, err := ephSK.ECDH(peer)
	if err != nil {
		return pqc.ErrInvalidKey
	}
	defer subtleext.ClearBytes(xSS)
	if !combineAndPack(out, pq, encapResult{xSS, ephSK.PublicKey().Bytes()}) {
		return pqc.ErrInvalidKey
	}
	return nil
}

func combineAndPack(out, pq, x encapResult) bool {
	var ss [SharedKeySize]byte
	defer subtleext.ClearBytes(ss[:])
	var packed [CiphertextSize]byte
	if !combineOpenSSH(&ss, pq.ss, x.ss) || !packOpenSSHCiphertextCore(&packed, pq.ct, x.ct) {
		return false
	}
	copy(out.ct, packed[:])
	copy(out.ss, ss[:])
	return true
}

func combineOpenSSH(out *[SharedKeySize]byte, pqSS, xSS []byte) bool {
	var ok bool
	secretmem.Do(func() {
		var inBuf [opensshCoreCombinerInputSize]byte
		ok = buildOpenSSHCombinerInputCore(&inBuf, pqSS, xSS)
		if ok {
			*out = sha512.Sum512(inBuf[:])
			subtleext.ClearBytes(inBuf[:])
		}
	})
	return ok
}

// PrivateKey is a sntrup761x25519-sha512 decapsulation key.
type PrivateKey struct {
	mu sync.RWMutex
	// +checklocks:mu
	destroyed bool
	// +checklocks:mu
	seed [SeedSize]byte
	// +checklocks:mu
	pq *sntrup.PrivateKey
	// +checklocks:mu
	x25 *ecdh.PrivateKey
	pub *PublicKey
}

// GenerateKey generates a fresh random sntrup761x25519-sha512 private key.
func GenerateKey() (*PrivateKey, error) {
	if err := executionPolicy(); err != nil {
		return nil, err
	}
	var seed [SeedSize]byte
	_, _ = rand.Read(seed[:])
	defer subtleext.Clear32(&seed)
	return ImportSeed(seed[:])
}

// GenerateKeyWithRNG generates a fresh sntrup761x25519-sha512 private key using provider.
func GenerateKeyWithRNG(provider rng.Provider) (*PrivateKey, error) {
	var seed [SeedSize]byte
	defer subtleext.Clear32(&seed)
	if err := entropy.Fill(provider, seed[:]); err != nil {
		return nil, err
	}
	return ImportSeed(seed[:])
}

// ImportSeed derives a sntrup761x25519-sha512 private key from a 32-byte seed.
func ImportSeed(seed []byte) (*PrivateKey, error) {
	if err := executionPolicy(); err != nil {
		return nil, err
	}
	if !validOpenSSHSeedLenCore(len(seed)) {
		return nil, pqc.ErrInvalidKey
	}
	var pqSeed [opensshCoreSeedSize]byte
	var xSeed [opensshCoreX25519Size]byte
	secretmem.Do(func() {
		var expanded [opensshCoreExpandedSeedSize]byte
		xof := keccak.NewSHAKE256()
		xof.Write([]byte(skgenDomain))
		xof.Write(seed)
		xof.Read(expanded[:])
		xof.Zeroize()
		splitOpenSSHExpandedSeedCore(&pqSeed, &xSeed, &expanded)
		subtleext.ClearBytes(expanded[:])
	})
	defer subtleext.Clear32(&pqSeed)
	defer subtleext.Clear32(&xSeed)

	pqSK, err := sntrup.SNTRUP761().ImportSeed(pqSeed[:])
	if err != nil {
		return nil, err
	}
	xSK, err := ecdh.X25519().NewPrivateKey(xSeed[:])
	if err != nil {
		pqSK.Destroy()
		return nil, err
	}

	var rawPK [PublicKeySize]byte
	pqRaw, err := pqSK.PublicKey().ExportRaw()
	if err != nil || !packOpenSSHPublicKeyCore(&rawPK, pqRaw, xSK.PublicKey().Bytes()) {
		pqSK.Destroy()
		return nil, pqc.ErrInvalidKey
	}
	pub := &PublicKey{pq: pqSK.PublicKey(), x25: xSK.PublicKey(), raw: rawPK, ok: true}

	var seedBuf [SeedSize]byte
	copy(seedBuf[:], seed)
	sk := &PrivateKey{seed: seedBuf, pq: pqSK, x25: xSK, pub: pub}
	subtleext.Clear32(&seedBuf)
	return sk, nil
}

// PublicKey returns the immutable public key corresponding to sk.
func (sk *PrivateKey) PublicKey() *PublicKey {
	if sk == nil {
		return nil
	}
	return sk.pub
}

// ExportSeed returns a fresh copy of the 32-byte root seed.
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
	if sk.pub == nil {
		return pqc.ErrInvalidKey
	}
	copy(dst, sk.seed[:])
	return nil
}

// Decapsulate derives the shared secret from ciphertext.
func (sk *PrivateKey) Decapsulate(ciphertext []byte) ([]byte, error) {
	if sk == nil {
		return nil, pqc.ErrInvalidKey
	}
	ss := make([]byte, SharedKeySize)
	if err := sk.DecapsulateTo(ss, ciphertext); err != nil {
		subtleext.ClearBytes(ss)
		return nil, err
	}
	return ss, nil
}

// +checklocksread:sk.mu
func (sk *PrivateKey) validateDecapInputs(sharedKey, ciphertext []byte) error {
	if sk.destroyed {
		return pqc.ErrKeyDestroyed
	}
	if sk.pub == nil || sk.pq == nil || sk.x25 == nil {
		return pqc.ErrInvalidKey
	}
	if err := executionPolicy(); err != nil {
		return err
	}
	ssOK, ctOK := validateOpenSSHDecapLensCore(len(sharedKey), len(ciphertext))
	if !ctOK {
		return pqc.ErrInvalidCiphertext
	}
	if !ssOK {
		return pqc.ErrShortBuffer
	}
	return nil
}

// DecapsulateTo writes the 64-byte OpenSSH combined secret into sharedKey.
func (sk *PrivateKey) DecapsulateTo(sharedKey, ciphertext []byte) error {
	if sk == nil {
		return pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if err := sk.validateDecapInputs(sharedKey, ciphertext); err != nil {
		return err
	}
	var pqCT [opensshCoreSNTRUPCTSize]byte
	var xCT [opensshCoreX25519Size]byte
	if !splitOpenSSHCiphertextCore(&pqCT, &xCT, ciphertext) {
		return pqc.ErrInvalidCiphertext
	}
	defer subtleext.ClearBytes(pqCT[:])
	defer subtleext.Clear32(&xCT)

	peerX, err := ecdh.X25519().NewPublicKey(xCT[:])
	if err != nil {
		return pqc.ErrInvalidCiphertext
	}
	xSS, err := sk.x25.ECDH(peerX)
	if err != nil {
		return pqc.ErrInvalidCiphertext
	}
	defer subtleext.ClearBytes(xSS)

	var pqSS [sntrup.SharedKeySize]byte
	if err := sk.pq.DecapsulateTo(pqSS[:], pqCT[:]); err != nil {
		return err
	}
	defer subtleext.Clear32(&pqSS)

	var ssBuf [SharedKeySize]byte
	if !combineOpenSSH(&ssBuf, pqSS[:], xSS) {
		subtleext.ClearBytes(ssBuf[:])
		subtleext.ClearBytes(sharedKey)
		return pqc.ErrInvalidCiphertext
	}
	copy(sharedKey, ssBuf[:])
	subtleext.ClearBytes(ssBuf[:])
	return nil
}

// Destroy wipes private key material and marks sk unusable.
//
//go:noinline
func (sk *PrivateKey) Destroy() {
	if sk == nil {
		return
	}
	sk.mu.Lock()
	defer sk.mu.Unlock()
	if sk.destroyed || sk.pub == nil {
		return
	}
	subtleext.Clear32(&sk.seed)
	if sk.pq != nil {
		sk.pq.Destroy()
		sk.pq = nil
	}
	sk.x25 = nil
	sk.destroyed = true
}

// Equal compares two private keys in constant time without lock-order deadlocks.
func (sk *PrivateKey) Equal(x crypto.PrivateKey) bool {
	other, ok := x.(*PrivateKey)
	if !ok || sk == nil || other == nil {
		return false
	}
	if sk == other {
		sk.mu.RLock()
		alive := !sk.destroyed && sk.pub != nil
		sk.mu.RUnlock()
		return alive
	}
	var a, b [SeedSize]byte
	okA := sk.copySeedSnapshot(&a)
	okB := other.copySeedSnapshot(&b)
	eq := okA && okB && subtleext.Equal32(&a, &b) == 1
	subtleext.Clear32(&a)
	subtleext.Clear32(&b)
	return eq
}

func (sk *PrivateKey) copySeedSnapshot(dst *[SeedSize]byte) bool {
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed || sk.pub == nil {
		return false
	}
	*dst = sk.seed
	return true
}
