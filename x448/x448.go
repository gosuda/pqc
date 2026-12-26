// Package x448 implements RFC 7748 X448 Diffie-Hellman over Curve448 in constant time
// backed by formally verified Goldilocks field arithmetic.
package x448

import (
	"crypto"
	"crypto/rand"
	"sync"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/secretmem"
	"gosuda.org/pqc/internal/subtleext"
)

const (
	// SeedSize is the length in bytes of an X448 private key seed.
	SeedSize = 56
	// PublicKeySize is the length in bytes of an X448 public key.
	PublicKeySize = 56
	// SharedKeySize is the length in bytes of an X448 shared secret.
	SharedKeySize = 56
)

func scalarMult(dst, scalar, point *[PublicKeySize]byte) {
	var k [SeedSize]byte
	copy(k[:], scalar[:])
	k[0] &= 252
	k[55] |= 128

	var x1, x2, z2, x3, z3 fieldElem
	feFromBytes(&x1, point)
	feOne(&x2)
	feZero(&z2)
	x3 = x1
	feOne(&z3)

	var a, aa, b, bb, e, c, d, da, cb, sum, diff, a24e, t fieldElem
	var swap uint8
	for bit := 447; bit >= 0; bit-- { // ct:public-loop
		kt := (k[bit/8] >> uint8(bit%8)) & 1
		swap ^= kt
		feCSwap(swap, &x2, &x3)
		feCSwap(swap, &z2, &z3)
		swap = kt

		feAdd(&a, &x2, &z2)
		feSqr(&aa, &a)
		feSub(&b, &x2, &z2)
		feSqr(&bb, &b)
		feSub(&e, &aa, &bb)
		feAdd(&c, &x3, &z3)
		feSub(&d, &x3, &z3)
		feMul(&da, &d, &a)
		feMul(&cb, &c, &b)
		feAdd(&sum, &da, &cb)
		feSqr(&x3, &sum)
		feSub(&diff, &da, &cb)
		feSqr(&diff, &diff)
		feMul(&z3, &x1, &diff)
		feMul(&x2, &aa, &bb)
		feMulA24(&a24e, &e)
		feAdd(&t, &aa, &a24e)
		feMul(&z2, &e, &t)
	}
	feCSwap(swap, &x2, &x3)
	feCSwap(swap, &z2, &z3)

	var z2Inv, res fieldElem
	feInv(&z2Inv, &z2)
	feMul(&res, &x2, &z2Inv)
	feToBytes(dst, &res)

	subtleext.Clear56(&k)
	for _, fe := range []*fieldElem{&x1, &x2, &z2, &x3, &z3, &a, &aa, &b, &bb, &e, &c, &d, &da, &cb, &sum, &diff, &a24e, &t, &z2Inv, &res} {
		subtleext.ClearU64(fe[:])
	}
}

func scalarBaseMult(dst, scalar *[PublicKeySize]byte) {
	var bp [PublicKeySize]byte
	bp[0] = 5
	scalarMult(dst, scalar, &bp)
}

// PublicKey is an immutable RFC 7748 X448 public key.
type PublicKey struct {
	raw [PublicKeySize]byte
	ok  bool
}

// NewPublicKey parses an X448 public key from its 56-byte RFC 7748 encoding.
// Non-canonical u >= p inputs are accepted and reduced modulo p during ECDH per RFC 7748.
func NewPublicKey(encoding []byte) (*PublicKey, error) {
	if len(encoding) != PublicKeySize {
		return nil, pqc.ErrInvalidKey
	}
	pk := &PublicKey{ok: true}
	copy(pk.raw[:], encoding)
	return pk, nil
}

// Bytes returns a fresh copy of the 56-byte X448 public key encoding, or nil if uninitialized.
func (pk *PublicKey) Bytes() []byte {
	if pk == nil || !pk.ok {
		return nil
	}
	out := make([]byte, PublicKeySize)
	copy(out, pk.raw[:])
	return out
}

// Equal reports whether pk and x represent the same X448 public key in constant time.
func (pk *PublicKey) Equal(x crypto.PublicKey) bool {
	other, ok := x.(*PublicKey)
	if !ok || pk == nil || other == nil || !pk.ok || !other.ok {
		return false
	}
	return subtleext.Equal56(&pk.raw, &other.raw) == 1
}

// PrivateKey is an RFC 7748 X448 private key.
type PrivateKey struct {
	mu sync.RWMutex
	// +checklocks:mu
	destroyed bool
	// +checklocks:mu
	seed [SeedSize]byte
	// +checklocks:mu
	pub *PublicKey // zeroize:public
}

// GenerateKey generates a fresh random X448 private key.
func GenerateKey() (*PrivateKey, error) {
	var seed [SeedSize]byte
	_, _ = rand.Read(seed[:])
	sk, err := NewPrivateKey(seed[:])
	subtleext.Clear56(&seed)
	return sk, err
}

// NewPrivateKey constructs an X448 private key from a 56-byte seed.
// The unclamped seed bytes are preserved verbatim for Seed/SeedTo, and clamping is
// applied to a stack copy during scalar multiplication per RFC 7748.
func NewPrivateKey(seed []byte) (*PrivateKey, error) {
	if len(seed) != SeedSize {
		return nil, pqc.ErrInvalidKey
	}
	var seedArr [SeedSize]byte
	copy(seedArr[:], seed)
	var pubRaw [PublicKeySize]byte
	secretmem.Do(func() {
		scalarBaseMult(&pubRaw, &seedArr)
	})
	sk := &PrivateKey{
		seed: seedArr,
		pub:  &PublicKey{raw: pubRaw, ok: true},
	}
	subtleext.Clear56(&seedArr)
	return sk, nil
}

// PublicKey returns the immutable public key corresponding to sk, or nil if uninitialized.
func (sk *PrivateKey) PublicKey() *PublicKey {
	if sk == nil {
		return nil
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	return sk.pub
}

// Seed returns a fresh copy of the 56-byte unclamped private seed.
func (sk *PrivateKey) Seed() ([]byte, error) {
	out := make([]byte, SeedSize)
	if err := sk.SeedTo(out); err != nil {
		return nil, err
	}
	return out, nil
}

// SeedTo writes the 56-byte unclamped private seed into dst without allocating.
func (sk *PrivateKey) SeedTo(dst []byte) error {
	if sk == nil {
		return pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed {
		return pqc.ErrKeyDestroyed
	}
	if sk.pub == nil || !sk.pub.ok {
		return pqc.ErrInvalidKey
	}
	if len(dst) != SeedSize {
		return pqc.ErrShortBuffer
	}
	copy(dst, sk.seed[:])
	return nil
}

// ECDH computes the 56-byte RFC 7748 X448 shared secret with remote.
// Low-order peer points that produce the all-zero output are rejected with pqc.ErrInvalidKey.
func (sk *PrivateKey) ECDH(remote *PublicKey) ([]byte, error) {
	out := make([]byte, SharedKeySize)
	if err := sk.ECDHTo(out, remote); err != nil {
		subtleext.ClearBytes(out)
		return nil, err
	}
	return out, nil
}

// ECDHTo writes the 56-byte RFC 7748 X448 shared secret with remote into dst without allocating.
// Low-order peer points that produce the all-zero output are rejected with pqc.ErrInvalidKey.
func (sk *PrivateKey) ECDHTo(dst []byte, remote *PublicKey) error {
	if sk == nil {
		return pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed {
		return pqc.ErrKeyDestroyed
	}
	if sk.pub == nil || !sk.pub.ok || remote == nil || !remote.ok {
		return pqc.ErrInvalidKey
	}
	if len(dst) != SharedKeySize {
		return pqc.ErrShortBuffer
	}
	var seedLocal [SeedSize]byte
	var peerRaw [PublicKeySize]byte
	var ss [SharedKeySize]byte
	seedLocal = sk.seed
	peerRaw = remote.raw
	secretmem.Do(func() {
		scalarMult(&ss, &seedLocal, &peerRaw)
	})
	isZero := subtleext.IsZero56(&ss)
	subtleext.Clear56(&seedLocal)
	if isZero == 1 {
		subtleext.Clear56(&ss)
		return pqc.ErrInvalidKey
	}
	copy(dst, ss[:])
	subtleext.Clear56(&ss)
	return nil
}

// Equal reports whether sk and x represent the same X448 private key in constant time.
func (sk *PrivateKey) Equal(x crypto.PrivateKey) bool {
	other, ok := x.(*PrivateKey)
	if !ok || sk == nil || other == nil {
		return false
	}
	if sk == other {
		sk.mu.RLock()
		alive := !sk.destroyed && sk.pub != nil && sk.pub.ok
		sk.mu.RUnlock()
		return alive
	}
	var a, b [SeedSize]byte
	okA := sk.copySeedSnapshot(&a)
	okB := other.copySeedSnapshot(&b)
	eq := okA && okB && subtleext.Equal56(&a, &b) == 1
	subtleext.Clear56(&a)
	subtleext.Clear56(&b)
	return eq
}

func (sk *PrivateKey) copySeedSnapshot(dst *[SeedSize]byte) bool {
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed || sk.pub == nil || !sk.pub.ok {
		return false
	}
	*dst = sk.seed
	return true
}

// Destroy wipes the private seed in place and marks sk unusable. Repeated calls are idempotent.
func (sk *PrivateKey) Destroy() {
	if sk == nil {
		return
	}
	sk.mu.Lock()
	defer sk.mu.Unlock()
	if sk.destroyed || sk.pub == nil {
		return
	}
	subtleext.Clear56(&sk.seed)
	sk.destroyed = true
}
