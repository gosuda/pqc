package xwing

import (
	"crypto"
	"crypto/ecdh"
	stdmlkem "crypto/mlkem"
	"crypto/mlkem/mlkemtest"
	"crypto/rand"
	"crypto/subtle"
	"sync"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/keccak"
	"gosuda.org/pqc/internal/kemdet"
	"gosuda.org/pqc/internal/secretmem"
	"gosuda.org/pqc/internal/subtleext"
)

const (
	// SeedSize is the 32-byte X-Wing master private key seed length.
	SeedSize = 32
	// PublicKeySize is the X-Wing encapsulation key length (1184B ML-KEM-768 || 32B X25519).
	PublicKeySize = stdmlkem.EncapsulationKeySize768 + 32
	// CiphertextSize is the X-Wing ciphertext length (1088B ML-KEM-768 || 32B X25519).
	CiphertextSize = stdmlkem.CiphertextSize768 + 32
	// SharedKeySize is the X-Wing combined shared secret length in bytes.
	SharedKeySize = 32
	// EncapsulationSeedSize is the deterministic encapsulation randomness length (32B ML-KEM || 32B X25519).
	EncapsulationSeedSize = 64
)

var xwingLabel = [6]byte{0x5c, 0x2e, 0x2f, 0x2f, 0x5e, 0x5c} // \./ + /^\

func combineSharedSecret(ssPQ, ssX, ctX, pkX []byte) [SharedKeySize]byte {
	s := keccak.NewSHA3256()
	s.Write(ssPQ)
	s.Write(ssX)
	s.Write(ctX)
	s.Write(pkX)
	s.Write(xwingLabel[:])
	var out [SharedKeySize]byte
	s.Read(out[:])
	s.Zeroize()
	return out
}

// PublicKey is an immutable X-Wing (MLKEM768-X25519) encapsulation key implementing crypto.Encapsulator.
type PublicKey struct {
	pq  *stdmlkem.EncapsulationKey768
	x   *ecdh.PublicKey
	raw [PublicKeySize]byte
	ok  bool
}

// NewPublicKey parses and validates a 1216-byte X-Wing encapsulation key,
// rejecting Curve25519 low-order points so Encapsulate never fails or panics on accepted keys.
func NewPublicKey(b []byte) (*PublicKey, error) {
	if len(b) != PublicKeySize {
		return nil, pqc.ErrInvalidKey
	}
	pq, err := stdmlkem.NewEncapsulationKey768(b[:stdmlkem.EncapsulationKeySize768])
	if err != nil {
		return nil, pqc.ErrInvalidKey
	}
	xPub, err := ecdh.X25519().NewPublicKey(b[stdmlkem.EncapsulationKeySize768:])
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

func (pk *PublicKey) mustInit() {
	if pk == nil || !pk.ok {
		panic("pqc: uninitialized public key")
	}
}

// Encapsulate generates a combined X-Wing shared secret and ciphertext, implementing crypto.Encapsulator.
func (pk *PublicKey) Encapsulate() (sharedKey, ciphertext []byte) {
	pk.mustInit()
	sharedKey = make([]byte, SharedKeySize)
	ciphertext = make([]byte, CiphertextSize)
	if err := pk.EncapsulateTo(sharedKey, ciphertext); err != nil {
		panic("pqc: xwing encapsulation failed: " + err.Error())
	}
	return sharedKey, ciphertext
}

// EncapsulateTo writes the X-Wing shared secret and ciphertext into caller-supplied exact-length buffers.
func (pk *PublicKey) EncapsulateTo(sharedKey, ciphertext []byte) error {
	pk.mustInit()
	if len(sharedKey) != SharedKeySize || len(ciphertext) != CiphertextSize {
		return pqc.ErrShortBuffer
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
	ssPQ, ctPQ := pk.pq.Encapsulate()

	var ss [SharedKeySize]byte
	var ctBuf [CiphertextSize]byte
	secretmem.Do(func() {
		ss = combineSharedSecret(ssPQ, ssX, ctX, pk.raw[stdmlkem.EncapsulationKeySize768:])
		subtleext.ClearBytes(ssPQ)
		subtleext.ClearBytes(ssX)
	})
	copy(ctBuf[:stdmlkem.CiphertextSize768], ctPQ)
	copy(ctBuf[stdmlkem.CiphertextSize768:], ctX)
	copy(sharedKey, ss[:])
	copy(ciphertext, ctBuf[:])
	subtleext.Clear32(&ss)
	return nil
}

// EncapsulateWithSeed implements internal/kemdet.Encapsulator for deterministic KATs via kem/kemtest.
func (pk *PublicKey) EncapsulateWithSeed(_ kemdet.Token, seed []byte) (sharedKey, ciphertext []byte, err error) {
	if pk == nil || !pk.ok {
		return nil, nil, pqc.ErrInvalidKey
	}
	if len(seed) != EncapsulationSeedSize {
		return nil, nil, pqc.ErrInvalidInput
	}
	ssPQ, ctPQ, err := mlkemtest.Encapsulate768(pk.pq, seed[:32])
	if err != nil {
		return nil, nil, err
	}
	ephX, err := ecdh.X25519().NewPrivateKey(seed[32:64])
	if err != nil {
		return nil, nil, pqc.ErrInvalidInput
	}
	ssX, err := ephX.ECDH(pk.x)
	if err != nil {
		return nil, nil, pqc.ErrInvalidKey
	}
	ctX := ephX.PublicKey().Bytes()
	ss := combineSharedSecret(ssPQ, ssX, ctX, pk.raw[stdmlkem.EncapsulationKeySize768:])
	subtleext.ClearBytes(ssPQ)
	subtleext.ClearBytes(ssX)

	ct := make([]byte, CiphertextSize)
	copy(ct[:stdmlkem.CiphertextSize768], ctPQ)
	copy(ct[stdmlkem.CiphertextSize768:], ctX)
	out := append([]byte(nil), ss[:]...)
	subtleext.Clear32(&ss)
	return out, ct, nil
}

// PrivateKey is an X-Wing (MLKEM768-X25519) decapsulation key implementing crypto.Decapsulator.
type PrivateKey struct {
	mu sync.RWMutex
	// +checklocks:mu
	destroyed bool
	// +checklocks:mu
	seed [SeedSize]byte
	// +checklocks:mu
	pq *stdmlkem.DecapsulationKey768
	// +checklocks:mu
	x   *ecdh.PrivateKey
	pub *PublicKey
}

// GenerateKey generates a fresh random X-Wing private key.
func GenerateKey() (*PrivateKey, error) {
	var seed [SeedSize]byte
	_, _ = rand.Read(seed[:])
	sk, err := NewPrivateKey(seed[:])
	subtleext.Clear32(&seed)
	return sk, err
}

// NewPrivateKey derives an X-Wing private key from a 32-byte master seed per draft-connolly-cfrg-xwing-kem-11.
func NewPrivateKey(seed []byte) (*PrivateKey, error) {
	if len(seed) != SeedSize {
		return nil, pqc.ErrInvalidKey
	}
	var expanded [96]byte
	xof := keccak.NewSHAKE256()
	xof.Write(seed)
	xof.Read(expanded[:])
	xof.Zeroize()
	defer subtleext.ClearBytes(expanded[:])

	pq, err := stdmlkem.NewDecapsulationKey768(expanded[:64])
	if err != nil {
		return nil, pqc.ErrInvalidKey
	}
	xPriv, err := ecdh.X25519().NewPrivateKey(expanded[64:96])
	if err != nil {
		return nil, pqc.ErrInvalidKey
	}
	var rawPK [PublicKeySize]byte
	copy(rawPK[:stdmlkem.EncapsulationKeySize768], pq.EncapsulationKey().Bytes())
	copy(rawPK[stdmlkem.EncapsulationKeySize768:], xPriv.PublicKey().Bytes())
	pub := &PublicKey{pq: pq.EncapsulationKey(), x: xPriv.PublicKey(), raw: rawPK, ok: true}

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

// Bytes returns a fresh copy of the 32-byte master seed, or nil if uninitialized or destroyed.
func (sk *PrivateKey) Bytes() []byte {
	if sk == nil {
		return nil
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed || !sk.isInitLocked() {
		return nil
	}
	out := make([]byte, SeedSize)
	copy(out, sk.seed[:])
	return out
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
	if len(sharedKey) != SharedKeySize {
		return pqc.ErrShortBuffer
	}
	if len(ciphertext) != CiphertextSize {
		return pqc.ErrInvalidCiphertext
	}
	return nil
}

// +checklocksread:sk.mu
func (sk *PrivateKey) decapsLocked(sharedKey, ciphertext []byte) error {
	if len(ciphertext) != CiphertextSize {
		return pqc.ErrInvalidCiphertext
	}
	ctPQ := ciphertext[:stdmlkem.CiphertextSize768]
	ctX := ciphertext[stdmlkem.CiphertextSize768:]
	ssPQ, err := sk.pq.Decapsulate(ctPQ)
	if err != nil {
		return pqc.ErrInvalidCiphertext
	}
	peerX, err := ecdh.X25519().NewPublicKey(ctX)
	if err != nil {
		subtleext.ClearBytes(ssPQ)
		return pqc.ErrInvalidCiphertext
	}
	ssX, err := sk.x.ECDH(peerX)
	if err != nil {
		subtleext.ClearBytes(ssPQ)
		return pqc.ErrInvalidCiphertext
	}
	var ss [SharedKeySize]byte
	pkX := sk.pub.raw[stdmlkem.EncapsulationKeySize768:]
	secretmem.Do(func() {
		ss = combineSharedSecret(ssPQ, ssX, ctX, pkX)
		subtleext.ClearBytes(ssPQ)
		subtleext.ClearBytes(ssX)
	})
	copy(sharedKey, ss[:])
	subtleext.Clear32(&ss)
	return nil
}

// Destroy wipes private key material and marks sk unusable. Repeated calls are idempotent.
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
