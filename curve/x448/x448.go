// Package x448 implements RFC 7748 X448 Diffie-Hellman over Curve448 in constant time
// backed by formally verified Goldilocks field arithmetic.
package x448

import (
	"crypto"
	"crypto/rand"
	"encoding/binary"
	"sync"
	"sync/atomic"

	"gosuda.org/pqc"
	internaled448 "gosuda.org/pqc/internal/ed448"
	"gosuda.org/pqc/internal/entropy"
	"gosuda.org/pqc/internal/policy"
	"gosuda.org/pqc/internal/secretmem"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/rng"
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

// Support reports whether op is available in this package under current policy.
func Support(op pqc.Operation) pqc.OperationSupport {
	switch op {
	case pqc.OpGenerateKey, pqc.OpImportSeed, pqc.OpImportPublicKey:
		return policy.Allow(pqc.BackendLocal)
	default:
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
}

// PublicKey is an immutable RFC 7748 X448 public key.
type PublicKey struct {
	raw [PublicKeySize]byte
	ok  bool
}

// ImportPublicKey parses an X448 public key from its 56-byte RFC 7748 encoding.
// Non-canonical u >= p inputs are accepted and reduced modulo p during ECDH per RFC 7748.
func ImportPublicKey(encoding []byte) (*PublicKey, error) {
	if !validX448KeyLen(len(encoding)) {
		return nil, pqc.ErrInvalidKey
	}
	pk := &PublicKey{ok: true}
	copy(pk.raw[:], encoding)
	return pk, nil
}

// ExportRaw returns a fresh copy of the 56-byte X448 public key encoding.
func (pk *PublicKey) ExportRaw() ([]byte, error) {
	if pk == nil || !pk.ok {
		return nil, pqc.ErrInvalidKey
	}
	raw := pk.raw
	return raw[:], nil
}

// Support reports whether pk can export its raw encoding.
func (pk *PublicKey) Support(op pqc.Operation) pqc.OperationSupport {
	if op != pqc.OpExportRaw {
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
	if pk == nil || !pk.ok {
		return policy.Deny(pqc.ErrInvalidKey)
	}
	return policy.Allow(pqc.BackendLocal)
}

// Equal reports whether pk and x represent the same X448 public key in constant time.
func (pk *PublicKey) Equal(x crypto.PublicKey) bool {
	other, ok := x.(*PublicKey)
	if !ok || pk == nil || other == nil || !pk.ok || !other.ok {
		return false
	}
	return subtleext.Equal56(&pk.raw, &other.raw) == 1
}

// PrivateKey is an RFC 7748 X448 private key safe for concurrent use. It must not be copied.
type PrivateKey struct {
	pub *PublicKey // immutable, zeroize:public

	words     [SeedSize / 8]atomic.Uint64
	destroyed atomic.Bool
	destroyMu sync.Mutex
}

// GenerateKey generates a fresh random X448 private key.
func GenerateKey() (*PrivateKey, error) {
	var seed [SeedSize]byte
	_, _ = rand.Read(seed[:])
	return importGeneratedSeed(&seed)
}

// GenerateKeyWithRNG generates a fresh X448 private key using provider.
func GenerateKeyWithRNG(provider rng.Provider) (*PrivateKey, error) {
	var seed [SeedSize]byte
	if err := entropy.Fill(provider, seed[:]); err != nil {
		return nil, err
	}
	return importGeneratedSeed(&seed)
}

func importGeneratedSeed(seed *[SeedSize]byte) (*PrivateKey, error) {
	sk, err := ImportSeed(seed[:])
	subtleext.Clear56(seed)
	return sk, err
}

// ImportSeed constructs an X448 private key from a 56-byte seed.
// The unclamped bytes are preserved verbatim; clamping is applied to a stack
// copy during scalar multiplication per RFC 7748.
func ImportSeed(seed []byte) (*PrivateKey, error) {
	if !validX448SeedLen(len(seed)) {
		return nil, pqc.ErrInvalidKey
	}
	var seedArr [SeedSize]byte
	copy(seedArr[:], seed)
	var pubRaw [PublicKeySize]byte
	secretmem.Do(func() {
		scalarBaseMult(&pubRaw, &seedArr)
	})
	sk := &PrivateKey{pub: &PublicKey{raw: pubRaw, ok: true}}
	for i := range sk.words {
		sk.words[i].Store(binary.LittleEndian.Uint64(seedArr[8*i:]))
	}
	subtleext.Clear56(&seedArr)
	return sk, nil
}

// PublicKey returns the immutable public key corresponding to sk, or nil if uninitialized.
func (sk *PrivateKey) PublicKey() *PublicKey {
	if sk == nil {
		return nil
	}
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

// ExportSeed returns a fresh copy of the 56-byte unclamped private seed.
func (sk *PrivateKey) ExportSeed() ([]byte, error) {
	out := make([]byte, SeedSize)
	if err := sk.copySeed(out); err != nil {
		return nil, err
	}
	return out, nil
}

// copySeed fills a private snapshot. No caller may publish dst on error.
func (sk *PrivateKey) copySeed(dst []byte) error {
	if err := sk.state(); err != nil {
		return err
	}
	return sk.snapshotSeed(dst)
}

// snapshotSeed requires a successful state check before any word is loaded.
func (sk *PrivateKey) snapshotSeed(dst []byte) error {
	for i := range SeedSize / 8 {
		binary.LittleEndian.PutUint64(dst[8*i:], sk.words[i].Load())
	}
	if sk.destroyed.Load() {
		subtleext.ClearBytes(dst)
		return pqc.ErrKeyDestroyed
	}
	return nil
}

// Support reports the availability of seed export or ECDH on sk.
func (sk *PrivateKey) Support(op pqc.Operation) pqc.OperationSupport {
	switch op {
	case pqc.OpExportSeed, pqc.OpECDH:
		if err := sk.state(); err != nil {
			return policy.Deny(err)
		}
		return policy.Allow(pqc.BackendLocal)
	default:
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
}

func (sk *PrivateKey) state() error {
	if sk == nil || sk.pub == nil {
		return pqc.ErrInvalidKey
	}
	if sk.destroyed.Load() {
		return pqc.ErrKeyDestroyed
	}
	return nil
}

// ECDH computes the 56-byte RFC 7748 X448 shared secret with remote.
// Low-order peer points that produce the all-zero output are rejected with pqc.ErrInvalidKey.
func (sk *PrivateKey) ECDH(remote *PublicKey) ([]byte, error) {
	out := make([]byte, SharedKeySize)
	if err := sk.ECDHTo(out, remote); err != nil {
		return nil, err
	}
	return out, nil
}

// ECDHTo writes the 56-byte RFC 7748 X448 shared secret with remote into dst without allocating.
// Dst must have length SharedKeySize and is unchanged on failure.
func (sk *PrivateKey) ECDHTo(dst []byte, remote *PublicKey) error {
	if err := sk.state(); err != nil {
		return err
	}
	if remote == nil || !remote.ok {
		return pqc.ErrInvalidKey
	}
	if !validX448SharedLen(len(dst)) {
		return pqc.ErrShortBuffer
	}
	var seedLocal [SeedSize]byte
	if err := sk.snapshotSeed(seedLocal[:]); err != nil {
		return err
	}
	peer := &remote.raw
	var ss [SharedKeySize]byte
	secretmem.Do(func() {
		scalarMult(&ss, &seedLocal, peer)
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
		return sk.state() == nil
	}
	var a, b [SeedSize]byte
	okA := sk.copySeed(a[:]) == nil
	okB := other.copySeed(b[:]) == nil
	eq := okA && okB && subtleext.Equal56(&a, &b) == 1
	subtleext.Clear56(&a)
	subtleext.Clear56(&b)
	return eq
}

// Destroy wipes the private seed in place and marks sk unusable. Repeated calls are idempotent.
func (sk *PrivateKey) Destroy() {
	if sk == nil || sk.pub == nil {
		return
	}
	sk.destroyMu.Lock()
	defer sk.destroyMu.Unlock()
	if sk.destroyed.CompareAndSwap(false, true) {
		subtleext.ClearAtomicU64(sk.words[:])
	}
}
