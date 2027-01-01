package mlkem

import (
	"crypto"
	"crypto/fips140"
	stdmlkem "crypto/mlkem"
	"crypto/rand"
	"crypto/subtle"
	"sync"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/secretmem"
	"gosuda.org/pqc/internal/slicealias"
	"gosuda.org/pqc/internal/subtleext"
)

// PublicKey is an immutable FIPS 203 ML-KEM encapsulation key implementing crypto.Encapsulator.
type PublicKey struct {
	params Parameters
	raw    [MLKEM1024PublicKeySize]byte
	rawLen int
	std768 *stdmlkem.EncapsulationKey768
	std1k  *stdmlkem.EncapsulationKey1024
}

// NewPublicKey parses and validates a FIPS 203 ML-KEM encapsulation key (including Section 7.2 modulus checks).
func NewPublicKey(params Parameters, b []byte) (*PublicKey, error) {
	spec, err := params.spec()
	if err != nil {
		return nil, err
	}
	if len(b) != spec.pkSize || spec.pkSize <= 0 || spec.pkSize > MLKEM1024PublicKeySize {
		return nil, pqc.ErrInvalidKey
	}
	std768, std1k, err := initPublicKeyStdlib(params, spec, b)
	if err != nil {
		return nil, err
	}
	pk := &PublicKey{params: params, rawLen: spec.pkSize, std768: std768, std1k: std1k}
	copy(pk.raw[:], b)
	return pk, nil
}

// Parameters returns the ML-KEM parameter set of pk.
func (pk *PublicKey) Parameters() Parameters {
	if pk == nil {
		return Parameters{}
	}
	return pk.params
}

func (pk *PublicKey) rawBytes() []byte {
	if pk == nil {
		return nil
	}
	n := pk.rawLen
	if n <= 0 || n > len(pk.raw) {
		return nil
	}
	return pk.raw[:n]
}

// Bytes returns a fresh copy of the encoded encapsulation key.
//
//go:noinline
func (pk *PublicKey) Bytes() []byte {
	raw := pk.rawBytes()
	if raw == nil {
		return nil
	}
	out := make([]byte, len(raw))
	copy(out, raw)
	return out
}

// Equal reports whether pk and x represent the same ML-KEM public key.
func (pk *PublicKey) Equal(x crypto.PublicKey) bool {
	other, ok := x.(*PublicKey)
	if !ok || pk == nil || other == nil || pk.params != other.params {
		return false
	}
	a, b := pk.rawBytes(), other.rawBytes()
	if a == nil || b == nil {
		return false
	}
	return subtle.ConstantTimeCompare(a, b) == 1
}

// Encapsulate generates a shared secret and ciphertext, implementing crypto.Encapsulator.
// Uses the formally verified cleanroom core by default; delegates ML-KEM-768 and ML-KEM-1024
// to Go stdlib crypto/mlkem when GODEBUG=fips140=on.
//
// nopanic:allow-stdlib-encapsulator
func (pk *PublicKey) Encapsulate() (sharedKey, ciphertext []byte) {
	if pk == nil || pk.rawLen == 0 {
		panic("pqc: uninitialized public key")
	}
	spec, err := pk.params.spec()
	if err != nil {
		panic("pqc: uninitialized public key")
	}
	if fips140.Enabled() {
		if pk.std768 != nil {
			return pk.std768.Encapsulate()
		}
		if pk.std1k != nil {
			return pk.std1k.Encapsulate()
		}
	}
	sharedKey = make([]byte, SharedKeySize)
	ciphertext = make([]byte, spec.ctSize)
	if err := pk.EncapsulateTo(sharedKey, ciphertext); err != nil {
		panic(err)
	}
	return sharedKey, ciphertext
}

func (pk *PublicKey) validateEncapToArgs(sharedKey, ciphertext []byte) (paramSpec, error) {
	if pk == nil || pk.rawLen == 0 {
		return paramSpec{}, pqc.ErrInvalidKey
	}
	spec, err := pk.params.spec()
	if err != nil {
		return paramSpec{}, err
	}
	if len(sharedKey) != SharedKeySize || len(ciphertext) != spec.ctSize {
		return paramSpec{}, pqc.ErrShortBuffer
	}
	if slicealias.AnyOverlap(sharedKey, ciphertext) {
		return paramSpec{}, pqc.ErrInvalidInput
	}
	return spec, nil
}

// EncapsulateTo writes the shared secret and ciphertext into caller-supplied exact-length buffers.
// Callers must pass non-overlapping sharedKey and ciphertext slices.
// Under GODEBUG=fips140=on, ML-KEM-768 and ML-KEM-1024 delegate to Go stdlib crypto/mlkem.
func (pk *PublicKey) EncapsulateTo(sharedKey, ciphertext []byte) error {
	spec, err := pk.validateEncapToArgs(sharedKey, ciphertext)
	if err != nil {
		return err
	}
	if fips140.Enabled() && (pk.std768 != nil || pk.std1k != nil) {
		ss, ct := pk.Encapsulate()
		copy(sharedKey, ss)
		copy(ciphertext, ct)
		subtleext.ClearBytes(ss)
		return nil
	}
	raw := pk.rawBytes()
	ctSize := spec.ctSize
	if raw == nil || ctSize <= 0 || ctSize > MLKEM1024CiphertextSize {
		return pqc.ErrInvalidKey
	}
	var m [32]byte
	_, _ = rand.Read(m[:])
	var ssBuf [SharedKeySize]byte
	var ctBuf [MLKEM1024CiphertextSize]byte
	ctSlice := ctBuf[:ctSize]
	secretmem.Do(func() {
		spec.encapsInternal(raw, &m, &ssBuf, ctSlice)
		subtleext.Clear32(&m)
	})
	copy(sharedKey, ssBuf[:])
	copy(ciphertext, ctSlice)
	subtleext.Clear32(&ssBuf)
	return nil
}

// PrivateKey is a FIPS 203 ML-KEM decapsulation key implementing crypto.Decapsulator.
// It is safe for concurrent use, including concurrent Destroy and Equal calls.
type PrivateKey struct {
	mu sync.RWMutex
	// +checklocks:mu
	destroyed bool
	params    Parameters
	// +checklocks:mu
	hasSeed bool
	// +checklocks:mu
	seed [SeedSize]byte
	// +checklocks:mu
	dk [MLKEM1024ExpandedKeySize]byte
	// +checklocks:mu
	dkLen int
	pub   *PublicKey
	// +checklocks:mu
	std768 *stdmlkem.DecapsulationKey768
	// +checklocks:mu
	std1k *stdmlkem.DecapsulationKey1024
}

// GenerateKey generates a fresh random FIPS 203 ML-KEM private key for params.
// Under GODEBUG=fips140=on, ML-KEM-768 and ML-KEM-1024 delegate directly to Go stdlib crypto/mlkem.
func GenerateKey(params Parameters) (*PrivateKey, error) {
	if _, err := params.spec(); err != nil {
		return nil, err
	}
	if fips140.Enabled() {
		switch params.id {
		case param768:
			return generateKeyStdlib768()
		case param1024:
			return generateKeyStdlib1024()
		case paramInvalid, param512:
		}
	}
	var seed [SeedSize]byte
	_, _ = rand.Read(seed[:])
	sk, err := NewPrivateKey(params, seed[:])
	subtleext.ClearBytes(seed[:])
	return sk, err
}

func validKeySizes(spec paramSpec) bool {
	return spec.pkSize > 0 && spec.pkSize <= MLKEM1024PublicKeySize && spec.dkSize > 0 && spec.dkSize <= MLKEM1024ExpandedKeySize
}

// NewPrivateKey derives an ML-KEM private key from a 64-byte FIPS 203 seed (d || z).
// Under GODEBUG=fips140=on, ML-KEM-768 and ML-KEM-1024 delegate directly to Go stdlib crypto/mlkem.
func NewPrivateKey(params Parameters, seed []byte) (*PrivateKey, error) {
	spec, err := params.spec()
	if err != nil {
		return nil, err
	}
	if len(seed) != SeedSize || !validKeySizes(spec) {
		return nil, pqc.ErrInvalidKey
	}
	if sk, ok, stdErr := newPrivateKeyStdlib(params, seed); ok {
		return sk, stdErr
	}
	return newPrivateKeyCleanroom(params, spec, seed)
}

func newPrivateKeyCleanroom(params Parameters, spec paramSpec, seed []byte) (*PrivateKey, error) {
	pkSize, dkSize := spec.pkSize, spec.dkSize
	if pkSize <= 0 || pkSize > MLKEM1024PublicKeySize || dkSize <= 0 || dkSize > MLKEM1024ExpandedKeySize {
		return nil, pqc.ErrInvalidKey
	}
	var seedBuf [SeedSize]byte
	var dkBuf [MLKEM1024ExpandedKeySize]byte
	var ekBuf [MLKEM1024PublicKeySize]byte
	copy(seedBuf[:], seed)
	ekSlice := ekBuf[:pkSize]
	dkSlice := dkBuf[:dkSize]
	secretmem.Do(func() {
		keyGenInternal(spec, &seedBuf, ekSlice, dkSlice)
	})

	pub, err := NewPublicKey(params, ekSlice)
	if err != nil {
		subtleext.ClearBytes(seedBuf[:])
		subtleext.ClearBytes(dkBuf[:])
		return nil, err
	}
	sk := &PrivateKey{
		params:  params,
		hasSeed: true,
		seed:    seedBuf,
		dk:      dkBuf,
		dkLen:   dkSize,
		pub:     pub,
	}
	subtleext.ClearBytes(seedBuf[:])
	subtleext.ClearBytes(dkBuf[:])
	return sk, nil
}

// NewPrivateKeyFromExpanded loads an expanded FIPS 203 decapsulation key after verifying
// Section 7.2 encapsulation key modulus bounds and Section 7.3 H(ek) consistency.
func NewPrivateKeyFromExpanded(params Parameters, dk []byte) (*PrivateKey, error) {
	spec, err := params.spec()
	if err != nil {
		return nil, err
	}
	var valid bool
	secretmem.Do(func() {
		valid = validateExpandedDK(spec, dk)
	})
	if !valid || spec.dkSize <= 0 || spec.dkSize > MLKEM1024ExpandedKeySize {
		return nil, pqc.ErrInvalidKey
	}
	ek := sliceRange(dk, spec.dkPKELen, spec.dkPKELen+spec.pkSize)
	pub, err := NewPublicKey(params, ek)
	if err != nil {
		return nil, err
	}
	var dkBuf [MLKEM1024ExpandedKeySize]byte
	copy(dkBuf[:], dk)
	sk := &PrivateKey{params: params, hasSeed: false, dk: dkBuf, dkLen: spec.dkSize, pub: pub}
	subtleext.ClearBytes(dkBuf[:])
	return sk, nil
}

// +checklocksread:sk.mu
func (sk *PrivateKey) isInitializedLocked() bool {
	return sk.dkLen > 0 || sk.std768 != nil || sk.std1k != nil
}

// +checklocksread:sk.mu
func (sk *PrivateKey) isExpandedOnlyFIPSLocked() bool {
	return fips140.Enabled() &&
		(sk.params.id == param768 || sk.params.id == param1024) &&
		!sk.hasSeed && sk.std768 == nil && sk.std1k == nil
}

// Parameters returns the ML-KEM parameter set of sk.
func (sk *PrivateKey) Parameters() Parameters {
	if sk == nil {
		return Parameters{}
	}
	return sk.params
}

// PublicKey returns the immutable public encapsulation key corresponding to sk.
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

// Seed returns a fresh copy of the 64-byte FIPS 203 seed (d || z), or pqc.ErrNoSeed if loaded from an expanded key.
func (sk *PrivateKey) Seed() ([]byte, error) {
	out := make([]byte, SeedSize)
	if err := sk.SeedTo(out); err != nil {
		return nil, err
	}
	return out, nil
}

// SeedTo writes the 64-byte FIPS 203 seed (d || z) into dst without allocating.
func (sk *PrivateKey) SeedTo(dst []byte) error {
	if sk == nil {
		return pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed {
		return pqc.ErrKeyDestroyed
	}
	if !sk.isInitializedLocked() {
		return pqc.ErrInvalidKey
	}
	if !sk.hasSeed {
		return pqc.ErrNoSeed
	}
	if len(dst) != SeedSize {
		return pqc.ErrShortBuffer
	}
	copy(dst, sk.seed[:])
	return nil
}

// +checklocksread:sk.mu
func (sk *PrivateKey) dkBytesLocked() []byte {
	n := sk.dkLen
	if n <= 0 || n > len(sk.dk) {
		return nil
	}
	return sk.dk[:n]
}

// ExpandedBytes returns a fresh copy of the expanded FIPS 203 decapsulation key.
// Under GODEBUG=fips140=on, stdlib-delegated ML-KEM-768 and ML-KEM-1024 keys return
// pqc.ErrUnsupportedSuite because Go stdlib crypto/mlkem exports seeds only.
func (sk *PrivateKey) ExpandedBytes() ([]byte, error) {
	if sk == nil {
		return nil, pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed {
		return nil, pqc.ErrKeyDestroyed
	}
	if !sk.isInitializedLocked() {
		return nil, pqc.ErrInvalidKey
	}
	if fips140.Enabled() && sk.dkLen == 0 {
		return nil, pqc.ErrUnsupportedSuite
	}
	raw := sk.dkBytesLocked()
	if raw == nil {
		return nil, pqc.ErrInvalidKey
	}
	out := make([]byte, len(raw))
	copy(out, raw)
	return out, nil
}

// Decapsulate derives the shared secret from ciphertext, implementing crypto.Decapsulator.
func (sk *PrivateKey) Decapsulate(ciphertext []byte) ([]byte, error) {
	if sk == nil {
		return nil, pqc.ErrInvalidKey
	}
	spec, err := sk.params.spec()
	if err != nil {
		return nil, err
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if err := sk.checkDecapsLocked(spec, ciphertext); err != nil {
		return nil, err
	}
	if fips140.Enabled() && (sk.std768 != nil || sk.std1k != nil) {
		return sk.decapsStdlibLocked(ciphertext)
	}
	var ss [SharedKeySize]byte
	dkSlice := sk.dkBytesLocked()
	if dkSlice == nil {
		return nil, pqc.ErrInvalidKey
	}
	secretmem.Do(func() {
		decapsInternal(spec, dkSlice, ciphertext, &ss)
	})
	out := make([]byte, SharedKeySize)
	copy(out, ss[:])
	subtleext.Clear32(&ss)
	return out, nil
}

// +checklocksread:sk.mu
func (sk *PrivateKey) checkDecapsLocked(spec paramSpec, ciphertext []byte) error {
	if sk.destroyed {
		return pqc.ErrKeyDestroyed
	}
	if !sk.isInitializedLocked() {
		return pqc.ErrInvalidKey
	}
	if sk.isExpandedOnlyFIPSLocked() {
		return pqc.ErrUnsupportedSuite
	}
	if len(ciphertext) != spec.ctSize {
		return pqc.ErrInvalidCiphertext
	}
	return nil
}

// +checklocksread:sk.mu
func (sk *PrivateKey) checkDecapsToLocked(spec paramSpec, sharedKey, ciphertext []byte) error {
	if sk.destroyed {
		return pqc.ErrKeyDestroyed
	}
	if !sk.isInitializedLocked() {
		return pqc.ErrInvalidKey
	}
	if sk.isExpandedOnlyFIPSLocked() {
		return pqc.ErrUnsupportedSuite
	}
	if len(sharedKey) != SharedKeySize {
		return pqc.ErrShortBuffer
	}
	if len(ciphertext) != spec.ctSize {
		return pqc.ErrInvalidCiphertext
	}
	return nil
}

// DecapsulateTo writes the decapsulated shared secret into a caller-supplied 32-byte buffer.
// Aliasing between sharedKey and ciphertext is safely handled via a stack temporary.
// Under GODEBUG=fips140=on, seed-backed ML-KEM-768 and ML-KEM-1024 delegate to Go stdlib crypto/mlkem.
func (sk *PrivateKey) DecapsulateTo(sharedKey, ciphertext []byte) error {
	if sk == nil {
		return pqc.ErrInvalidKey
	}
	spec, err := sk.params.spec()
	if err != nil {
		return err
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if err := sk.checkDecapsToLocked(spec, sharedKey, ciphertext); err != nil {
		return err
	}
	if fips140.Enabled() && (sk.std768 != nil || sk.std1k != nil) {
		return sk.decapsStdlibToLocked(sharedKey, ciphertext)
	}
	var ss [SharedKeySize]byte
	dkSlice := sk.dkBytesLocked()
	if dkSlice == nil {
		return pqc.ErrInvalidKey
	}
	secretmem.Do(func() {
		decapsInternal(spec, dkSlice, ciphertext, &ss)
	})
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
	if sk.destroyed || !sk.isInitializedLocked() {
		return
	}
	subtleext.ClearBytes(sk.seed[:])
	subtleext.ClearBytes(sk.dk[:])
	sk.dkLen = 0
	sk.hasSeed = false
	sk.std768 = nil
	sk.std1k = nil
	sk.destroyed = true
}

type equalSnapshot struct {
	alive   bool
	hasSeed bool
	seed    [SeedSize]byte
	dk      [MLKEM1024ExpandedKeySize]byte
	dkLen   int32
}

// Equal compares two ML-KEM private keys in constant time without lock-order deadlocks.
func (sk *PrivateKey) Equal(x crypto.PrivateKey) bool {
	other, ok := x.(*PrivateKey)
	if !ok || sk == nil || other == nil || sk.params != other.params {
		return false
	}
	if sk == other {
		return sk.isAlive()
	}
	spec, err := sk.params.spec()
	if err != nil {
		return false
	}
	var snapA, snapB equalSnapshot
	sk.snapshotForEqual(&snapA)
	other.snapshotForEqual(&snapB)
	eq := compareEqualSnapshots(spec, &snapA, &snapB)
	subtleext.ClearBytes(snapA.seed[:])
	subtleext.ClearBytes(snapA.dk[:])
	subtleext.ClearBytes(snapB.seed[:])
	subtleext.ClearBytes(snapB.dk[:])
	return eq
}

func ensureExpandedSnapshot(spec paramSpec, snap *equalSnapshot) bool {
	if snap.dkLen > 0 {
		return true
	}
	return expandSnapshotForEqual(spec, snap)
}

func compareEqualSnapshots(spec paramSpec, a, b *equalSnapshot) bool {
	if !a.alive || !b.alive {
		return false
	}
	if a.hasSeed && b.hasSeed {
		return subtle.ConstantTimeCompare(a.seed[:], b.seed[:]) == 1
	}
	if !ensureExpandedSnapshot(spec, a) || !ensureExpandedSnapshot(spec, b) {
		return false
	}
	nA, nB := int(a.dkLen), int(b.dkLen)
	return nA == nB && subtle.ConstantTimeCompare(sliceRange(a.dk[:], 0, nA), sliceRange(b.dk[:], 0, nB)) == 1
}

func expandSnapshotForEqual(spec paramSpec, snap *equalSnapshot) bool {
	pkSize, dkSize := spec.pkSize, spec.dkSize
	if !snap.hasSeed || pkSize <= 0 || pkSize > MLKEM1024PublicKeySize || dkSize <= 0 || dkSize > MLKEM1024ExpandedKeySize {
		return false
	}
	var ekBuf [MLKEM1024PublicKeySize]byte
	ekSlice := ekBuf[:pkSize]
	dkSlice := snap.dk[:dkSize]
	secretmem.Do(func() {
		keyGenInternal(spec, &snap.seed, ekSlice, dkSlice)
	})
	subtleext.ClearBytes(ekBuf[:])
	snap.dkLen = int32(dkSize)
	return true
}

func (sk *PrivateKey) isAlive() bool {
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	return !sk.destroyed && sk.isInitializedLocked()
}

func (sk *PrivateKey) snapshotForEqual(dst *equalSnapshot) {
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed || !sk.isInitializedLocked() {
		return
	}
	dst.alive = true
	dst.hasSeed = sk.hasSeed
	if sk.hasSeed {
		dst.seed = sk.seed
	}
	if raw := sk.dkBytesLocked(); raw != nil {
		n := copy(dst.dk[:], raw)
		dst.dkLen = int32(n) //nolint:gosec // n <= MLKEM1024ExpandedKeySize (3168)
	}
}
