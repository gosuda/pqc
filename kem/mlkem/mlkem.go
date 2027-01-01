package mlkem

import (
	"bytes"
	"crypto"
	stdmlkem "crypto/mlkem"
	"crypto/rand"
	"crypto/subtle"
	"sync"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/entropy"
	"gosuda.org/pqc/internal/secretmem"
	"gosuda.org/pqc/internal/slicealias"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/rng"
)

// PublicKey is an immutable FIPS 203 ML-KEM encapsulation key.
type PublicKey struct {
	params Parameters
	raw    [MLKEM1024PublicKeySize]byte
	rawLen int
	std768 *stdmlkem.EncapsulationKey768
	std1k  *stdmlkem.EncapsulationKey1024
}

// ImportPublicKey parses a canonical FIPS 203 ML-KEM encapsulation key.
func (p Parameters) ImportPublicKey(raw []byte) (*PublicKey, error) {
	if s := p.Support(pqc.OpImportPublicKey); !s.Allowed {
		return nil, s.Reason
	}
	spec := paramTable[p.id]
	if len(raw) != spec.pkSize {
		return nil, pqc.ErrInvalidKey
	}
	std768, std1k, err := initPublicKeyStdlib(p, spec, raw)
	if err != nil {
		return nil, err
	}
	pk := &PublicKey{params: p, rawLen: spec.pkSize, std768: std768, std1k: std1k}
	copy(pk.raw[:], raw)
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
	if pk == nil || pk.rawLen == 0 {
		return nil
	}
	return pk.raw[:pk.rawLen]
}

// ExportRaw returns a fresh copy of the encoded encapsulation key.
//
//go:noinline
func (pk *PublicKey) ExportRaw() ([]byte, error) {
	if s := pk.Support(pqc.OpExportRaw); !s.Allowed {
		return nil, s.Reason
	}
	return bytes.Clone(pk.rawBytes()), nil
}

// Equal reports whether pk and x represent the same ML-KEM public key.
func (pk *PublicKey) Equal(x crypto.PublicKey) bool {
	other, ok := x.(*PublicKey)
	if !ok || pk == nil || other == nil || pk.params != other.params {
		return false
	}
	a, b := pk.rawBytes(), other.rawBytes()
	return a != nil && b != nil && subtle.ConstantTimeCompare(a, b) == 1
}

// Encapsulate generates a fresh shared secret and ciphertext using crypto/rand
// or the selected standard backend's random source.
func (pk *PublicKey) Encapsulate() (sharedKey, ciphertext []byte, err error) {
	if pk == nil {
		return nil, nil, pqc.ErrInvalidKey
	}
	if support := pk.Support(pqc.OpEncapsulate); !support.Allowed {
		return nil, nil, support.Reason
	}
	if std := pk.stdEncapsulator(); std != nil {
		sharedKey, ciphertext = std.Encapsulate()
		return sharedKey, ciphertext, nil
	}
	sharedKey, ciphertext = encapsulateRandomLocal(pk.params, pk.rawBytes())
	return sharedKey, ciphertext, nil
}

func encapsulateRandomLocal(p Parameters, raw []byte) (sharedKey, ciphertext []byte) {
	var m [EncapsulationSeedSize]byte
	_, _ = rand.Read(m[:])
	return encapsulateLocal(p, raw, &m)
}

// EncapsulateWithRNG generates a shared secret and ciphertext using provider.
// The standard backend does not support explicit encapsulation randomness.
func (pk *PublicKey) EncapsulateWithRNG(provider rng.Provider) (sharedKey, ciphertext []byte, err error) {
	if pk == nil {
		return nil, nil, pqc.ErrInvalidKey
	}
	support := pk.Support(pqc.OpEncapsulate)
	if !support.Allowed {
		return nil, nil, support.Reason
	}
	if support.Backend == pqc.BackendStandard {
		if err := entropy.Validate(provider); err != nil {
			return nil, nil, err
		}
		return nil, nil, pqc.ErrUnsupportedSuite
	}
	var m [EncapsulationSeedSize]byte
	if err := entropy.Fill(provider, m[:]); err != nil {
		return nil, nil, err
	}
	sharedKey, ciphertext = encapsulateLocal(pk.params, pk.rawBytes(), &m)
	return sharedKey, ciphertext, nil
}

func (pk *PublicKey) validateEncapToArgs(sharedKey, ciphertext []byte) (paramSpec, error) {
	if pk == nil {
		return paramSpec{}, pqc.ErrInvalidKey
	}
	if support := pk.Support(pqc.OpEncapsulate); !support.Allowed {
		return paramSpec{}, support.Reason
	}
	spec := paramTable[pk.params.id]
	if len(sharedKey) != SharedKeySize || len(ciphertext) != spec.ctSize {
		return paramSpec{}, pqc.ErrShortBuffer
	}
	if slicealias.AnyOverlap(sharedKey, ciphertext) {
		return paramSpec{}, pqc.ErrInvalidInput
	}
	return spec, nil
}

// EncapsulateTo writes the shared secret and ciphertext into exact-length,
// non-overlapping output buffers.
func (pk *PublicKey) EncapsulateTo(sharedKey, ciphertext []byte) error {
	spec, err := pk.validateEncapToArgs(sharedKey, ciphertext)
	if err != nil {
		return err
	}
	if std := pk.stdEncapsulator(); std != nil {
		ss, ct := std.Encapsulate()
		copy(sharedKey, ss)
		copy(ciphertext, ct)
		subtleext.ClearBytes(ss)
		return nil
	}
	encapsulateToLocal(spec, pk.rawBytes(), sharedKey, ciphertext)
	return nil
}

func encapsulateToLocal(spec paramSpec, raw, sharedKey, ciphertext []byte) {
	var m [EncapsulationSeedSize]byte
	_, _ = rand.Read(m[:])
	var ss [SharedKeySize]byte
	var scratch [MLKEM1024CiphertextSize]byte
	ct := scratch[:spec.ctSize]
	secretmem.Do(func() {
		spec.encapsInternal(raw, &m, &ss, ct)
		subtleext.Clear32(&m)
	})
	copy(sharedKey, ss[:])
	copy(ciphertext, ct)
	subtleext.Clear32(&ss)
}

func encapsulateLocal(p Parameters, raw []byte, m *[EncapsulationSeedSize]byte) (sharedKey, ciphertext []byte) {
	spec := paramTable[p.id]
	ss := new([SharedKeySize]byte)
	ct := make([]byte, spec.ctSize)
	secretmem.Do(func() {
		spec.encapsInternal(raw, m, ss, ct)
		subtleext.Clear32(m)
	})
	return ss[:], ct
}

// PrivateKey is a FIPS 203 ML-KEM decapsulation key. It is safe for concurrent
// use, including concurrent Destroy and Equal calls.
type PrivateKey struct {
	mu sync.RWMutex
	// +checklocks:mu
	destroyed bool
	params    Parameters
	hasSeed   bool
	// +checklocks:mu
	seed [SeedSize]byte
	// +checklocks:mu
	dk  []byte
	pub *PublicKey
	// +checklocks:mu
	std768 *stdmlkem.DecapsulationKey768
	// +checklocks:mu
	std1k *stdmlkem.DecapsulationKey1024
}

// GenerateKey generates a fresh ML-KEM private key using the selected backend.
func GenerateKey(params Parameters) (*PrivateKey, error) {
	support := params.Support(pqc.OpGenerateKey)
	if !support.Allowed {
		return nil, support.Reason
	}
	if support.Backend == pqc.BackendStandard {
		if params.id == param768 {
			return generateKeyStdlib768()
		}
		return generateKeyStdlib1024()
	}
	var seed [SeedSize]byte
	_, _ = rand.Read(seed[:])
	sk := newPrivateKeyLocal(params, paramTable[params.id], &seed)
	subtleext.ClearBytes(seed[:])
	return sk, nil
}

// GenerateKeyWithRNG generates a fresh ML-KEM private key using provider.
func GenerateKeyWithRNG(params Parameters, provider rng.Provider) (*PrivateKey, error) {
	if support := params.Support(pqc.OpGenerateKey); !support.Allowed {
		return nil, support.Reason
	}
	var seed [SeedSize]byte
	if err := entropy.Fill(provider, seed[:]); err != nil {
		return nil, err
	}
	sk, err := params.ImportSeed(seed[:])
	subtleext.ClearBytes(seed[:])
	return sk, err
}

// ImportSeed derives an ML-KEM private key from a 64-byte FIPS 203 seed (d || z).
func (p Parameters) ImportSeed(seed []byte) (*PrivateKey, error) {
	support := p.Support(pqc.OpImportSeed)
	if !support.Allowed {
		return nil, support.Reason
	}
	if len(seed) != SeedSize {
		return nil, pqc.ErrInvalidKey
	}
	if support.Backend == pqc.BackendStandard {
		if p.id == param768 {
			return newPrivateKeyStdlib768(seed)
		}
		return newPrivateKeyStdlib1024(seed)
	}
	return newPrivateKeyLocal(p, paramTable[p.id], (*[SeedSize]byte)(seed)), nil
}

func newPrivateKeyLocal(params Parameters, spec paramSpec, seed *[SeedSize]byte) *PrivateKey {
	pub := &PublicKey{params: params, rawLen: spec.pkSize}
	ek := pub.raw[:spec.pkSize]
	dk := make([]byte, spec.dkSize)
	secretmem.Do(func() {
		keyGenInternal(spec, seed, ek, dk)
	})
	return &PrivateKey{params: params, hasSeed: true, seed: *seed, dk: dk, pub: pub}
}

// ImportExpandedKey imports an expanded FIPS 203 decapsulation key. It checks
// canonical coefficients, H(ek), and agreement of the encapsulation and
// decapsulation keys on a local pairwise test. It does not recover a seed.
func (p Parameters) ImportExpandedKey(dk []byte) (*PrivateKey, error) {
	if support := p.Support(pqc.OpImportExpandedKey); !support.Allowed {
		return nil, support.Reason
	}
	spec := paramTable[p.id]
	var valid bool
	secretmem.Do(func() {
		valid = validateExpandedDK(spec, dk) && checkExpandedPair(spec, dk)
	})
	if !valid {
		return nil, pqc.ErrInvalidKey
	}
	pub := &PublicKey{params: p, rawLen: spec.pkSize}
	copy(pub.raw[:], sliceRange(dk, spec.dkPKELen, spec.dkPKELen+spec.pkSize))
	return &PrivateKey{params: p, dk: bytes.Clone(dk), pub: pub}, nil
}

// checkExpandedPair runs only on a structurally valid key with local operations
// permitted. The fixed message is used only for this check, never for output.
func checkExpandedPair(spec paramSpec, dk []byte) bool {
	ek := sliceRange(dk, spec.dkPKELen, spec.dkPKELen+spec.pkSize)
	var message [EncapsulationSeedSize]byte
	var ciphertext [MLKEM1024CiphertextSize]byte
	var want, got [SharedKeySize]byte
	ct := ciphertext[:spec.ctSize]
	spec.encapsInternal(ek, &message, &want, ct)
	decapsInternal(spec, dk, ct, &got)
	valid := subtleext.Equal32(&want, &got) == 1
	subtleext.Clear32(&want)
	subtleext.Clear32(&got)
	return valid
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

// Public returns the immutable ML-KEM encapsulation key as a crypto.PublicKey.
func (sk *PrivateKey) Public() crypto.PublicKey {
	if pk := sk.PublicKey(); pk != nil {
		return pk
	}
	return nil
}

// ExportSeed returns a fresh copy of the FIPS 203 seed, or pqc.ErrNoSeed.
func (sk *PrivateKey) ExportSeed() ([]byte, error) {
	out := make([]byte, SeedSize)
	if err := sk.exportSeedTo(out); err != nil {
		return nil, err
	}
	return out, nil
}

func (sk *PrivateKey) exportSeedTo(dst []byte) error {
	if sk == nil {
		return pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if support := sk.supportLocked(pqc.OpExportSeed); !support.Allowed {
		return support.Reason
	}
	copy(dst, sk.seed[:])
	return nil
}

// ExportExpanded returns a fresh copy of the expanded FIPS 203 decapsulation
// key. A key held by the standard backend returns pqc.ErrKeyNotExportable.
func (sk *PrivateKey) ExportExpanded() ([]byte, error) {
	if sk == nil {
		return nil, pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if support := sk.supportLocked(pqc.OpExportExpanded); !support.Allowed {
		return nil, support.Reason
	}
	return bytes.Clone(sk.dk), nil
}

// Decapsulate derives the shared secret from ciphertext. Invalid ciphertexts
// of the correct length produce the FIPS 203 implicit-rejection secret.
func (sk *PrivateKey) Decapsulate(ciphertext []byte) ([]byte, error) {
	if sk == nil {
		return nil, pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	support := sk.supportLocked(pqc.OpDecapsulate)
	if !support.Allowed {
		return nil, support.Reason
	}
	spec := paramTable[sk.params.id]
	if len(ciphertext) != spec.ctSize {
		return nil, pqc.ErrInvalidCiphertext
	}
	if support.Backend == pqc.BackendStandard {
		return sk.decapsStdlibLocked(ciphertext)
	}
	ss := new([SharedKeySize]byte)
	dk := sk.dk
	secretmem.Do(func() {
		decapsInternal(spec, dk, ciphertext, ss)
	})
	return ss[:], nil
}

// DecapsulateTo writes the shared secret to an exact-length output buffer.
// The output may overlap ciphertext, including at a nonzero offset.
func (sk *PrivateKey) DecapsulateTo(sharedKey, ciphertext []byte) error {
	if sk == nil {
		return pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	support := sk.supportLocked(pqc.OpDecapsulate)
	if !support.Allowed {
		return support.Reason
	}
	if len(sharedKey) != SharedKeySize {
		return pqc.ErrShortBuffer
	}
	spec := paramTable[sk.params.id]
	if len(ciphertext) != spec.ctSize {
		return pqc.ErrInvalidCiphertext
	}
	if support.Backend == pqc.BackendStandard {
		return sk.decapsStdlibToLocked(sharedKey, ciphertext)
	}
	decapsulateLocal(spec, sk.dk, ciphertext, sharedKey)
	return nil
}

func decapsulateLocal(spec paramSpec, dk, ciphertext, sharedKey []byte) {
	// Ciphertext may overlap the caller's output, but not the core's output.
	var ss [SharedKeySize]byte
	secretmem.Do(func() {
		decapsInternal(spec, dk, ciphertext, &ss)
	})
	copy(sharedKey, ss[:])
	subtleext.Clear32(&ss)
}

// Destroy wipes owned key material and waits for current readers to finish.
// It cannot wipe any standard-library objects or bytes previously exported.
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
	subtleext.ClearBytes(sk.seed[:])
	subtleext.ClearBytes(sk.dk)
	sk.dk = nil
	sk.std768 = nil
	sk.std1k = nil
	sk.destroyed = true
}

// Equal compares the available ML-KEM private key material in constant time.
func (sk *PrivateKey) Equal(x crypto.PrivateKey) bool {
	other, ok := x.(*PrivateKey)
	if !ok || sk == nil || other == nil || sk.params != other.params {
		return false
	}
	if sk == other {
		return sk.isAlive()
	}
	if sk.hasSeed && other.hasSeed {
		return sk.equalSeeds(other)
	}
	return sk.equalExpanded(other)
}

func (sk *PrivateKey) isAlive() bool {
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	return !sk.destroyed && sk.pub != nil
}

func (sk *PrivateKey) equalSeeds(other *PrivateKey) bool {
	var seed [SeedSize]byte
	if err := sk.exportSeedTo(seed[:]); err != nil {
		return false
	}
	defer subtleext.ClearBytes(seed[:])
	other.mu.RLock()
	defer other.mu.RUnlock()
	return !other.destroyed && subtle.ConstantTimeCompare(seed[:], other.seed[:]) == 1
}

func (sk *PrivateKey) equalExpanded(other *PrivateKey) bool {
	var expanded [MLKEM1024ExpandedKeySize]byte
	sk.mu.RLock()
	n := copy(expanded[:], sk.dk)
	sk.mu.RUnlock()
	if n == 0 {
		return false
	}
	defer subtleext.ClearBytes(expanded[:n])
	other.mu.RLock()
	defer other.mu.RUnlock()
	return subtle.ConstantTimeCompare(expanded[:n], other.dk) == 1
}
