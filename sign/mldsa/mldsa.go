package mldsa

import (
	"crypto"
	"crypto/fips140"
	"crypto/rand"
	"crypto/sha3"
	"crypto/subtle"
	"slices"
	"sync"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/entropy"
	"gosuda.org/pqc/internal/keccak"
	"gosuda.org/pqc/internal/prehash"
	"gosuda.org/pqc/internal/secretmem"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/rng"
)

// PublicKey is an immutable FIPS 204 ML-DSA verification key.
type PublicKey struct {
	params Parameters
	raw    [MLDSA87PublicKeySize]byte
	rawLen int
	tr     [64]byte
	std    stdPublicBackend
}

// ImportPublicKey validates and copies a FIPS 204 ML-DSA public key.
func (params Parameters) ImportPublicKey(encoding []byte) (*PublicKey, error) {
	if err := params.Support(pqc.OpImportPublicKey).Reason; err != nil {
		return nil, err
	}
	pkSize := params.PublicKeySize()
	if len(encoding) != pkSize {
		return nil, pqc.ErrInvalidKey
	}
	stdPub, err := initStdPublic(params, encoding)
	if err != nil {
		return nil, err
	}
	pk := &PublicKey{params: params, rawLen: pkSize, std: stdPub}
	copy(pk.raw[:], encoding)
	sumSHAKE256FIPSOrCleanroom(pk.tr[:], sliceRange(pk.raw[:], 0, pkSize))
	return pk, nil
}

func sumSHAKE256FIPSOrCleanroom(dst, src []byte) {
	if fips140.Enabled() {
		xof := sha3.NewSHAKE256()
		_, _ = xof.Write(src)
		_, _ = xof.Read(dst)
		return
	}
	keccak.SumSHAKE256(dst, src)
}

func computeHashMuFIPSOrCleanroom(tr *[64]byte, ctx string, oid *[prehash.OIDSize]byte, digest []byte) [MuSize]byte {
	ctxBytes := []byte(ctx)
	if !fips140.Enabled() {
		return computeHashMu(tr, ctxBytes, oid, digest)
	}
	var out [MuSize]byte
	xof := sha3.NewSHAKE256()
	_, _ = xof.Write(tr[:])
	hdr := [2]byte{1, byte(len(ctxBytes) & 0xFF)}
	_, _ = xof.Write(hdr[:])
	if len(ctxBytes) > 0 {
		_, _ = xof.Write(ctxBytes)
	}
	_, _ = xof.Write(oid[:])
	_, _ = xof.Write(digest)
	_, _ = xof.Read(out[:])
	return out
}

// Parameters returns the ML-DSA parameter set of pk.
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
	if n < MLDSA44PublicKeySize || n > len(pk.raw) {
		return nil
	}
	return pk.raw[:n]
}

// ExportRaw returns a caller-owned copy of the FIPS 204 public key.
func (pk *PublicKey) ExportRaw() ([]byte, error) {
	raw := pk.rawBytes()
	if raw == nil {
		return nil, pqc.ErrInvalidKey
	}
	return slices.Clone(raw), nil
}

// Equal reports whether pk and x represent the same ML-DSA public key.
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

// PrivateKey is a FIPS 204 ML-DSA signing key. Use AsSigner for Go's
// standard signing interfaces. A PrivateKey must not be copied.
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
	local *localKeyMaterial
	pub   *PublicKey
	// +checklocks:mu
	std stdPrivateBackend
}

type localKeyMaterial struct {
	raw      [MLDSA87ExpandedKeySize]byte
	expanded expandedSK
}

// Only local keys allocate expanded material. Keeping the handle and its
// material in the same allocation avoids an extra allocation on the local path.
type localPrivateKey struct {
	key      PrivateKey
	material localKeyMaterial
}

// GenerateKey generates a fresh random FIPS 204 ML-DSA private key.
// Under GODEBUG=fips140=on on Go 1.27+, key generation delegates directly to Go stdlib crypto/mldsa.
func GenerateKey(params Parameters) (*PrivateKey, error) {
	if err := params.Support(pqc.OpGenerateKey).Reason; err != nil {
		return nil, err
	}
	if sk, ok, err := generateKeyStdlib(params); ok {
		return sk, err
	}
	var seed [SeedSize]byte
	defer subtleext.Clear32(&seed)
	_, _ = rand.Read(seed[:])
	return params.ImportSeed(seed[:])
}

// GenerateKeyWithRNG generates a key using a required external entropy provider.
func GenerateKeyWithRNG(params Parameters, provider rng.Provider) (*PrivateKey, error) {
	if err := params.Support(pqc.OpGenerateKey).Reason; err != nil {
		return nil, err
	}
	var seed [SeedSize]byte
	defer subtleext.Clear32(&seed)
	if err := entropy.Fill(provider, seed[:]); err != nil {
		return nil, err
	}
	return params.ImportSeed(seed[:])
}

// ImportSeed derives an ML-DSA key from a 32-byte FIPS 204 seed (ξ).
func (params Parameters) ImportSeed(seed []byte) (*PrivateKey, error) {
	spec, err := params.spec()
	if err != nil {
		return nil, err
	}
	if err := keyOperationSupport(pqc.OpImportSeed).Reason; err != nil {
		return nil, err
	}
	if len(seed) != SeedSize {
		return nil, pqc.ErrInvalidKey
	}
	if sk, ok, stdErr := newPrivateKeyStdlib(params, seed); ok {
		return sk, stdErr
	}
	return newPrivateKeyCleanroom(params, spec, seed)
}

func newPrivateKeyCleanroom(params Parameters, spec paramSpec, seed []byte) (*PrivateKey, error) {
	pkSize, skSize := spec.pkSize, spec.skSize
	if pkSize <= 0 || pkSize > MLDSA87PublicKeySize || skSize <= 0 || skSize > MLDSA87ExpandedKeySize {
		return nil, pqc.ErrInvalidKey
	}
	var seedBuf [SeedSize]byte
	var raw [MLDSA87ExpandedKeySize]byte
	var exp expandedSK
	var pkBuf [MLDSA87PublicKeySize]byte
	copy(seedBuf[:], seed)
	pkSlice := pkBuf[:pkSize]
	skSlice := raw[:skSize]
	secretmem.Do(func() {
		keyGenInternal(spec, &seedBuf, pkSlice, skSlice)
		decodeSK(spec, skSlice, &exp)
	})
	pub := &PublicKey{params: params, rawLen: pkSize, tr: exp.tr}
	copy(pub.raw[:], pkSlice)
	local := &localPrivateKey{material: localKeyMaterial{raw: raw, expanded: exp}}
	local.key = PrivateKey{
		params:  params,
		seed:    seedBuf,
		hasSeed: true,
		local:   &local.material,
		pub:     pub,
	}
	subtleext.Clear32(&seedBuf)
	subtleext.ClearBytes(raw[:])
	clearExpandedSK(&exp)
	return &local.key, nil
}

// ImportExpandedKey loads an expanded FIPS 204 ML-DSA key and validates its components.
func (params Parameters) ImportExpandedKey(encoded []byte) (*PrivateKey, error) {
	spec, err := params.spec()
	if err != nil {
		return nil, err
	}
	if err := keyOperationSupport(pqc.OpImportExpandedKey).Reason; err != nil {
		return nil, err
	}
	pkSize, skSize := spec.pkSize, spec.skSize
	if len(encoded) != skSize {
		return nil, pqc.ErrInvalidKey
	}
	var exp expandedSK
	var pkBuf [MLDSA87PublicKeySize]byte
	pkSlice := sliceRange(pkBuf[:], 0, pkSize)
	var valid bool
	secretmem.Do(func() {
		valid = decodeSK(spec, encoded, &exp) && verifyExpandedConsistency(spec, &exp, pkSlice)
	})
	if !valid {
		clearExpandedSK(&exp)
		return nil, pqc.ErrInvalidKey
	}
	pub, err := params.ImportPublicKey(pkSlice)
	if err != nil {
		clearExpandedSK(&exp)
		return nil, err
	}
	local := &localPrivateKey{material: localKeyMaterial{expanded: exp}}
	clearExpandedSK(&exp)
	copy(local.material.raw[:], encoded)
	local.key = PrivateKey{params: params, local: &local.material, pub: pub}
	return &local.key, nil
}

func verifyExpandedConsistency(spec paramSpec, exp *expandedSK, pkOut []byte) bool {
	t0Match := derivePKFromExpandedSK(spec, exp, pkOut)
	var gotTR [64]byte
	sumSHAKE256FIPSOrCleanroom(gotTR[:], pkOut)
	return t0Match && subtle.ConstantTimeCompare(gotTR[:], exp.tr[:]) == 1
}

// +checklocksread:sk.mu
func (sk *PrivateKey) activePublicLocked() (*PublicKey, error) {
	if sk.destroyed {
		return nil, pqc.ErrKeyDestroyed
	}
	pk := sk.pub
	if pk == nil {
		return nil, pqc.ErrInvalidKey
	}
	return pk, nil
}

// Parameters returns the ML-DSA parameter set of sk.
func (sk *PrivateKey) Parameters() Parameters {
	if sk == nil {
		return Parameters{}
	}
	return sk.params
}

// PublicKey returns the immutable verification key corresponding to sk.
func (sk *PrivateKey) PublicKey() *PublicKey {
	if sk == nil {
		return nil
	}
	return sk.pub
}

// Public returns the immutable public key as a crypto.PublicKey.
func (sk *PrivateKey) Public() crypto.PublicKey {
	pk := sk.PublicKey()
	if pk == nil {
		return nil
	}
	return pk
}

// ExportSeed returns a caller-owned seed copy, or pqc.ErrNoSeed for an expanded-only key.
func (sk *PrivateKey) ExportSeed() ([]byte, error) {
	out := new([SeedSize]byte)
	if err := sk.exportSeed(out); err != nil {
		return nil, err
	}
	return out[:], nil
}

func (sk *PrivateKey) exportSeed(dst *[SeedSize]byte) error {
	if sk == nil {
		return pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if err := sk.supportLocked(pqc.OpExportSeed).Reason; err != nil {
		return err
	}
	*dst = sk.seed
	return nil
}

// +checklocksread:sk.mu
func (sk *PrivateKey) skBytesLocked() []byte {
	if sk.local == nil {
		return nil
	}
	n := sk.params.ExpandedPrivateKeySize()
	return sliceRange(sk.local.raw[:], 0, n)
}

// ExportExpanded returns a caller-owned copy of the expanded FIPS 204 key.
// Standard-backed keys return pqc.ErrKeyNotExportable because their backend
// exports only seeds.
func (sk *PrivateKey) ExportExpanded() ([]byte, error) {
	if sk == nil {
		return nil, pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if err := sk.supportLocked(pqc.OpExportExpanded).Reason; err != nil {
		return nil, err
	}
	return slices.Clone(sk.skBytesLocked()), nil
}

// Destroy wipes private key material and marks sk unusable. Repeated calls are idempotent.
func (sk *PrivateKey) Destroy() {
	if sk == nil {
		return
	}
	sk.mu.Lock()
	defer sk.mu.Unlock()
	if _, err := sk.activePublicLocked(); err != nil {
		return
	}
	subtleext.Clear32(&sk.seed)
	if sk.local != nil {
		sk.local.destroy()
		sk.local = nil
	}
	sk.hasSeed = false
	sk.std.release()
	sk.destroyed = true
}

func (local *localKeyMaterial) destroy() {
	subtleext.ClearBytes(local.raw[:])
	clearExpandedSK(&local.expanded)
}
