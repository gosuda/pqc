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

func initPublicKeyStdlib(params Parameters, spec paramSpec, b []byte) (*stdmlkem.EncapsulationKey768, *stdmlkem.EncapsulationKey1024, error) {
	if !fips140.Enabled() {
		if !validateEKCanonical(spec.k, b) {
			return nil, nil, pqc.ErrInvalidKey
		}
		return nil, nil, nil
	}
	switch params.id {
	case param768:
		ek, err := stdmlkem.NewEncapsulationKey768(b)
		if err != nil {
			return nil, nil, pqc.ErrInvalidKey
		}
		return ek, nil, nil
	case param1024:
		ek, err := stdmlkem.NewEncapsulationKey1024(b)
		if err != nil {
			return nil, nil, pqc.ErrInvalidKey
		}
		return nil, ek, nil
	case param512:
		if !validateEKCanonical(spec.k, b) {
			return nil, nil, pqc.ErrInvalidKey
		}
		return nil, nil, nil
	default:
		return nil, nil, pqc.ErrInvalidKey
	}
}

func (pk *PublicKey) usesStdlib() bool {
	return pk != nil && (pk.std768 != nil || pk.std1k != nil)
}

// FromStdlib768 wraps a Go stdlib ML-KEM-768 encapsulation key.
func FromStdlib768(ek *stdmlkem.EncapsulationKey768) (*PublicKey, error) {
	if ek == nil {
		return nil, pqc.ErrInvalidKey
	}
	return NewPublicKey(MLKEM768(), ek.Bytes())
}

// FromStdlib1024 wraps a Go stdlib ML-KEM-1024 encapsulation key.
func FromStdlib1024(ek *stdmlkem.EncapsulationKey1024) (*PublicKey, error) {
	if ek == nil {
		return nil, pqc.ErrInvalidKey
	}
	return NewPublicKey(MLKEM1024(), ek.Bytes())
}

// ToStdlib768 returns a Go stdlib *crypto/mlkem.EncapsulationKey768 for ML-KEM-768 keys.
func (pk *PublicKey) ToStdlib768() (*stdmlkem.EncapsulationKey768, error) {
	if pk == nil || pk.params.id != param768 {
		return nil, pqc.ErrInvalidKey
	}
	if pk.std768 != nil {
		return pk.std768, nil
	}
	raw := pk.rawBytes()
	if raw == nil {
		return nil, pqc.ErrInvalidKey
	}
	ek, err := stdmlkem.NewEncapsulationKey768(raw)
	if err != nil {
		return nil, pqc.ErrInvalidKey
	}
	return ek, nil
}

// ToStdlib1024 returns a Go stdlib *crypto/mlkem.EncapsulationKey1024 for ML-KEM-1024 keys.
func (pk *PublicKey) ToStdlib1024() (*stdmlkem.EncapsulationKey1024, error) {
	if pk == nil || pk.params.id != param1024 {
		return nil, pqc.ErrInvalidKey
	}
	if pk.std1k != nil {
		return pk.std1k, nil
	}
	raw := pk.rawBytes()
	if raw == nil {
		return nil, pqc.ErrInvalidKey
	}
	ek, err := stdmlkem.NewEncapsulationKey1024(raw)
	if err != nil {
		return nil, pqc.ErrInvalidKey
	}
	return ek, nil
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
	_ = pk.EncapsulateTo(sharedKey, ciphertext)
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
func GenerateKey(params Parameters) (*PrivateKey, error) {
	if _, err := params.spec(); err != nil {
		return nil, err
	}
	var seed [SeedSize]byte
	_, _ = rand.Read(seed[:])
	sk, err := NewPrivateKey(params, seed[:])
	subtleext.ClearBytes(seed[:])
	return sk, err
}

// NewPrivateKey derives an ML-KEM private key from a 64-byte FIPS 203 seed (d || z).
func NewPrivateKey(params Parameters, seed []byte) (*PrivateKey, error) {
	spec, err := params.spec()
	if err != nil {
		return nil, err
	}
	pkSize, dkSize := spec.pkSize, spec.dkSize
	if len(seed) != SeedSize || pkSize <= 0 || pkSize > MLKEM1024PublicKeySize || dkSize <= 0 || dkSize > MLKEM1024ExpandedKeySize {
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

	pub, std768, std1k, err := buildStdlibPrivateKey(params, seed, ekSlice)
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
		std768:  std768,
		std1k:   std1k,
	}
	subtleext.ClearBytes(seedBuf[:])
	subtleext.ClearBytes(dkBuf[:])
	return sk, nil
}

func buildStdlib768(seed []byte) (*PublicKey, *stdmlkem.DecapsulationKey768, error) {
	dk, err := stdmlkem.NewDecapsulationKey768(seed)
	if err != nil {
		return nil, nil, pqc.ErrInvalidKey
	}
	pub, err := FromStdlib768(dk.EncapsulationKey())
	if err != nil {
		return nil, nil, err
	}
	return pub, dk, nil
}

func buildStdlib1024(seed []byte) (*PublicKey, *stdmlkem.DecapsulationKey1024, error) {
	dk, err := stdmlkem.NewDecapsulationKey1024(seed)
	if err != nil {
		return nil, nil, pqc.ErrInvalidKey
	}
	pub, err := FromStdlib1024(dk.EncapsulationKey())
	if err != nil {
		return nil, nil, err
	}
	return pub, dk, nil
}

func buildStdlibPrivateKey(params Parameters, seed, ekBytes []byte) (*PublicKey, *stdmlkem.DecapsulationKey768, *stdmlkem.DecapsulationKey1024, error) {
	if fips140.Enabled() {
		switch params.id {
		case param768:
			pub, dk, err := buildStdlib768(seed)
			return pub, dk, nil, err
		case param1024:
			pub, dk, err := buildStdlib1024(seed)
			return pub, nil, dk, err
		case paramInvalid, param512:
		}
	}
	pub, err := NewPublicKey(params, ekBytes)
	if err != nil {
		return nil, nil, nil, err
	}
	return pub, nil, nil, nil
}

func (sk *PrivateKey) usesStdlib() bool {
	if sk == nil {
		return false
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	return sk.std768 != nil || sk.std1k != nil
}

// NewPrivateKeyFromExpanded loads an expanded FIPS 203 decapsulation key after verifying
// Section 7.2 encapsulation key modulus bounds and Section 7.3 H(ek) consistency.
func NewPrivateKeyFromExpanded(params Parameters, dk []byte) (*PrivateKey, error) {
	spec, err := params.spec()
	if err != nil {
		return nil, err
	}
	if !validateExpandedDK(spec, dk) || spec.dkSize <= 0 || spec.dkSize > MLKEM1024ExpandedKeySize {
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

// FromStdlibPrivate768 wraps a Go stdlib ML-KEM-768 decapsulation key.
func FromStdlibPrivate768(dk *stdmlkem.DecapsulationKey768) (*PrivateKey, error) {
	if dk == nil {
		return nil, pqc.ErrInvalidKey
	}
	seed := dk.Bytes()
	defer subtleext.ClearBytes(seed)
	return NewPrivateKey(MLKEM768(), seed)
}

// FromStdlibPrivate1024 wraps a Go stdlib ML-KEM-1024 decapsulation key.
func FromStdlibPrivate1024(dk *stdmlkem.DecapsulationKey1024) (*PrivateKey, error) {
	if dk == nil {
		return nil, pqc.ErrInvalidKey
	}
	seed := dk.Bytes()
	defer subtleext.ClearBytes(seed)
	return NewPrivateKey(MLKEM1024(), seed)
}

// +checklocksread:sk.mu
func (sk *PrivateKey) cachedStdlibLocked(wantID paramID) (*stdmlkem.DecapsulationKey768, *stdmlkem.DecapsulationKey1024, bool) {
	if wantID == param768 && sk.std768 != nil {
		return sk.std768, nil, true
	}
	if wantID == param1024 && sk.std1k != nil {
		return nil, sk.std1k, true
	}
	return nil, nil, false
}

func (sk *PrivateKey) snapshotSeedForStdlib(wantID paramID) (seedBuf [SeedSize]byte, std768 *stdmlkem.DecapsulationKey768, std1k *stdmlkem.DecapsulationKey1024, err error) {
	if sk == nil || sk.params.id != wantID {
		return seedBuf, nil, nil, pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed {
		return seedBuf, nil, nil, pqc.ErrKeyDestroyed
	}
	if s768, s1k, ok := sk.cachedStdlibLocked(wantID); ok {
		return seedBuf, s768, s1k, nil
	}
	if !sk.hasSeed || sk.dkLen == 0 {
		return seedBuf, nil, nil, pqc.ErrInvalidKey
	}
	return sk.seed, nil, nil, nil
}

// ToStdlib768 returns a Go stdlib *crypto/mlkem.DecapsulationKey768 for seed-backed ML-KEM-768 keys.
func (sk *PrivateKey) ToStdlib768() (*stdmlkem.DecapsulationKey768, error) {
	seedBuf, cached, _, err := sk.snapshotSeedForStdlib(param768)
	if err != nil || cached != nil {
		return cached, err
	}
	defer subtleext.ClearBytes(seedBuf[:])
	dk, err := stdmlkem.NewDecapsulationKey768(seedBuf[:])
	if err != nil {
		return nil, pqc.ErrInvalidKey
	}
	return dk, nil
}

// ToStdlib1024 returns a Go stdlib *crypto/mlkem.DecapsulationKey1024 for seed-backed ML-KEM-1024 keys.
func (sk *PrivateKey) ToStdlib1024() (*stdmlkem.DecapsulationKey1024, error) {
	seedBuf, _, cached, err := sk.snapshotSeedForStdlib(param1024)
	if err != nil || cached != nil {
		return cached, err
	}
	defer subtleext.ClearBytes(seedBuf[:])
	dk, err := stdmlkem.NewDecapsulationKey1024(seedBuf[:])
	if err != nil {
		return nil, pqc.ErrInvalidKey
	}
	return dk, nil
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
	if sk.dkLen == 0 {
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
func (sk *PrivateKey) ExpandedBytes() ([]byte, error) {
	if sk == nil {
		return nil, pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed {
		return nil, pqc.ErrKeyDestroyed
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
	if sk.destroyed {
		return nil, pqc.ErrKeyDestroyed
	}
	if len(ciphertext) != spec.ctSize {
		return nil, pqc.ErrInvalidCiphertext
	}
	if fips140.Enabled() {
		if sk.std768 != nil {
			return sk.std768.Decapsulate(ciphertext)
		}
		if sk.std1k != nil {
			return sk.std1k.Decapsulate(ciphertext)
		}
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
func (sk *PrivateKey) checkDecapsToLocked(spec paramSpec, sharedKey, ciphertext []byte) error {
	if sk.destroyed {
		return pqc.ErrKeyDestroyed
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

// +checklocksread:sk.mu
func (sk *PrivateKey) decapsStdlibToLocked(sharedKey, ciphertext []byte) error {
	var ss []byte
	var err error
	if sk.std768 != nil {
		ss, err = sk.std768.Decapsulate(ciphertext)
	} else {
		ss, err = sk.std1k.Decapsulate(ciphertext)
	}
	if err != nil {
		return pqc.ErrInvalidCiphertext
	}
	copy(sharedKey, ss)
	subtleext.ClearBytes(ss)
	return nil
}

// Destroy wipes private key material and marks sk unusable. Repeated calls are idempotent.
func (sk *PrivateKey) Destroy() {
	if sk == nil {
		return
	}
	sk.mu.Lock()
	defer sk.mu.Unlock()
	if sk.destroyed || sk.dkLen == 0 {
		return
	}
	subtleext.ClearBytes(sk.seed[:])
	subtleext.ClearBytes(sk.dk[:])
	sk.std768 = nil
	sk.std1k = nil
	sk.destroyed = true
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
	var bufA, bufB [MLKEM1024ExpandedKeySize]byte
	nA, okA := sk.copyExpandedSnapshot(&bufA)
	nB, okB := other.copyExpandedSnapshot(&bufB)
	eq := okA && okB && nA == nB && subtle.ConstantTimeCompare(sliceRange(bufA[:], 0, nA), sliceRange(bufB[:], 0, nB)) == 1
	subtleext.ClearBytes(bufA[:])
	subtleext.ClearBytes(bufB[:])
	return eq
}

func (sk *PrivateKey) isAlive() bool {
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	return !sk.destroyed && sk.dkLen > 0
}

func (sk *PrivateKey) copyExpandedSnapshot(dst *[MLKEM1024ExpandedKeySize]byte) (int, bool) {
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed {
		return 0, false
	}
	raw := sk.dkBytesLocked()
	if raw == nil {
		return 0, false
	}
	copy(dst[:], raw)
	return len(raw), true
}
