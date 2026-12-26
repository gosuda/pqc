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

var xwingLabel = [6]byte{0x5c, 0x2e, 0x2f, 0x2f, 0x5e, 0x5c} // \./ + /^\

func combineSharedSecret(ssPQ, ssX, ctX, pkX []byte) [SharedKeySize]byte {
	var out [SharedKeySize]byte
	if fips140.Enabled() {
		h := sha3.New256()
		_, _ = h.Write(ssPQ)
		_, _ = h.Write(ssX)
		_, _ = h.Write(ctX)
		_, _ = h.Write(pkX)
		_, _ = h.Write(xwingLabel[:])
		h.Sum(out[:0])
		return out
	}
	s := keccak.NewSHA3256()
	s.Write(ssPQ)
	s.Write(ssX)
	s.Write(ctX)
	s.Write(pkX)
	s.Write(xwingLabel[:])
	s.Read(out[:])
	s.Zeroize()
	return out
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
	if len(b) != PublicKeySize {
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

// EncapsulateTo writes the X-Wing shared secret and ciphertext into caller-supplied exact-length buffers.
func (pk *PublicKey) EncapsulateTo(sharedKey, ciphertext []byte) error {
	if pk == nil || !pk.ok {
		return pqc.ErrInvalidKey
	}
	if len(sharedKey) != SharedKeySize || len(ciphertext) != CiphertextSize {
		return pqc.ErrShortBuffer
	}
	if slicealias.AnyOverlap(sharedKey, ciphertext) {
		return pqc.ErrInvalidInput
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
	secretmem.Do(func() {
		ss = combineSharedSecret(ssPQ[:], ssX, ctX, pk.raw[mlkem.MLKEM768PublicKeySize:])
		subtleext.Clear32(&ssPQ)
		subtleext.ClearBytes(ssX)
	})
	copy(ctBuf[:mlkem.MLKEM768CiphertextSize], ctPQ[:])
	copy(ctBuf[mlkem.MLKEM768CiphertextSize:], ctX)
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
	if fips140.Enabled() {
		sx := sha3.NewSHAKE256()
		_, _ = sx.Write(seed)
		_, _ = sx.Read(expanded[:])
	} else {
		xof := keccak.NewSHAKE256()
		xof.Write(seed)
		xof.Read(expanded[:])
		xof.Zeroize()
	}
	defer subtleext.ClearBytes(expanded[:])

	pq, err := mlkem.NewPrivateKey(mlkem.MLKEM768(), expanded[:64])
	if err != nil {
		return nil, pqc.ErrInvalidKey
	}
	xPriv, err := ecdh.X25519().NewPrivateKey(expanded[64:96])
	if err != nil {
		pq.Destroy()
		return nil, pqc.ErrInvalidKey
	}
	var rawPK [PublicKeySize]byte
	copy(rawPK[:mlkem.MLKEM768PublicKeySize], pq.PublicKey().Bytes())
	copy(rawPK[mlkem.MLKEM768PublicKeySize:], xPriv.PublicKey().Bytes())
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
	if len(dst) != SeedSize {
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
	pkX := sk.pub.raw[mlkem.MLKEM768PublicKeySize:]
	secretmem.Do(func() {
		ss = combineSharedSecret(ssPQ[:], ssX, ctX, pkX)
		subtleext.Clear32(&ssPQ)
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
