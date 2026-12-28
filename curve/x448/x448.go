// Package x448 implements RFC 7748 X448 Diffie-Hellman over Curve448 in constant time
// backed by formally verified Goldilocks field arithmetic.
package x448

import (
	"crypto"
	"crypto/rand"
	"sync"

	"gosuda.org/pqc"
	internaled448 "gosuda.org/pqc/internal/ed448"
	"gosuda.org/pqc/internal/secretmem"
	"gosuda.org/pqc/internal/subtleext"
)

var (
	_ interface {
		Public() crypto.PublicKey
		Equal(crypto.PrivateKey) bool
	} = (*PrivateKey)(nil)
	_ interface {
		Equal(crypto.PublicKey) bool
	} = (*PublicKey)(nil)
)

type x448LadderState struct {
	x1   fieldElem
	x2   fieldElem
	z2   fieldElem
	x3   fieldElem
	z3   fieldElem
	swap uint8
}

//go:noinline
func x448LadderStep(st *x448LadderState) {
	swap := st.swap & 1
	feCSwap(swap, &st.x2, &st.x3)
	feCSwap(swap, &st.z2, &st.z3)

	var a, aa, b, bb, e, c, d, da, cb, sum, diff, a24e, t fieldElem
	feAdd(&a, &st.x2, &st.z2)
	feSqr(&aa, &a)
	feSub(&b, &st.x2, &st.z2)
	feSqr(&bb, &b)
	feSub(&e, &aa, &bb)
	feAdd(&c, &st.x3, &st.z3)
	feSub(&d, &st.x3, &st.z3)
	feMul(&da, &d, &a)
	feMul(&cb, &c, &b)
	feAdd(&sum, &da, &cb)
	feSqr(&st.x3, &sum)
	feSub(&diff, &da, &cb)
	feSqr(&diff, &diff)
	feMul(&st.z3, &st.x1, &diff)
	feMul(&st.x2, &aa, &bb)
	feMulA24(&a24e, &e)
	feAdd(&t, &aa, &a24e)
	feMul(&st.z2, &e, &t)
}

func scalarMult(dst, scalar, point *[PublicKeySize]byte) {
	var k [SeedSize]byte
	x448ClampScalarCopy(&k, scalar)

	var st x448LadderState
	feFromBytes(&st.x1, point)
	feOne(&st.x2)
	feZero(&st.z2)
	st.x3 = st.x1
	feOne(&st.z3)

	sched := initX448LadderSchedule()
	for !x448LadderFinished(sched) { // ct:public-loop
		nextSched, _, byteIdx, bitOff, ok := stepX448LadderSchedule(sched)
		if !ok {
			break
		}
		sched = nextSched
		kt, bitOK := x448ReadScalarBit(&k, byteIdx, bitOff)
		if !bitOK {
			break
		}
		st.swap ^= kt
		x448LadderStep(&st)
		st.swap = kt
	}
	feCSwap(st.swap, &st.x2, &st.x3)
	feCSwap(st.swap, &st.z2, &st.z3)

	var z2Inv, res fieldElem
	feInv(&z2Inv, &st.z2)
	feMul(&res, &st.x2, &z2Inv)
	feToBytes(dst, &res)

	subtleext.Clear56(&k)
	st.swap = 0
	for _, fe := range []*fieldElem{&st.x1, &st.x2, &st.z2, &st.x3, &st.z3, &z2Inv, &res} {
		subtleext.ClearU64(fe[:])
	}
}

func scalarBaseMult(dst, scalar *[PublicKeySize]byte) {
	internaled448.ScalarBaseMultX448(dst, scalar)
}

// Security returns the security metadata for RFC 7748 X448 Diffie-Hellman.
func Security() pqc.Security {
	return pqc.Security{
		Category:      pqc.CategoryNone,
		IND:           pqc.INDNone,
		Reject:        pqc.RejectExplicit,
		ClassicalBits: 224,
		ConstantTime:  true,
		FIPS:          pqc.FIPSNone,
		Status:        pqc.StatusFinal,
		Assumptions:   pqc.AssumptionECC,
	}
}

// PublicKey is an immutable RFC 7748 X448 public key.
type PublicKey struct {
	raw [PublicKeySize]byte
	ok  bool
}

// NewPublicKey parses an X448 public key from its 56-byte RFC 7748 encoding.
// Non-canonical u >= p inputs are accepted and reduced modulo p during ECDH per RFC 7748.
func NewPublicKey(encoding []byte) (*PublicKey, error) {
	if !validX448KeyLen(len(encoding)) {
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
	if !validX448SeedLen(len(seed)) {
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

// Public returns the public key corresponding to sk as a crypto.PublicKey,
// or nil if sk is nil or uninitialized.
func (sk *PrivateKey) Public() crypto.PublicKey {
	pk := sk.PublicKey()
	if pk == nil {
		return nil
	}
	return pk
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
	if !validX448SeedLen(len(dst)) {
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
	if !validX448SharedLen(len(dst)) {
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
	isZero := subtleext.IsZero56(&ss) == 1
	subtleext.Clear56(&seedLocal)
	if !x448AcceptSharedSecret(isZero) {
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
