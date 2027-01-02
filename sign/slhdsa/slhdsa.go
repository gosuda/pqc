package slhdsa

import (
	"crypto"
	"crypto/rand"
	"crypto/subtle"
	"encoding/binary"
	"slices"
	"sync"
	"sync/atomic"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/entropy"
	"gosuda.org/pqc/internal/secretmem"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/rng"
)

// PublicKey is an immutable FIPS 205 SLH-DSA verification key.
type PublicKey struct {
	params Parameters
	raw    [maxPKSize]byte
	rawLen int
}

// ImportPublicKey imports a FIPS 205 public key (PK.seed || PK.root) with p's mode.
func (p Parameters) ImportPublicKey(raw []byte) (*PublicKey, error) {
	if err := p.Support(pqc.OpImportPublicKey).Reason; err != nil {
		return nil, err
	}
	spec, _ := p.spec()
	if len(raw) != 2*spec.n {
		return nil, pqc.ErrInvalidKey
	}
	pk := &PublicKey{params: p, rawLen: len(raw)}
	copy(pk.raw[:], raw)
	return pk, nil
}

// Parameters returns the parameter set and signature mode of pk.
func (pk *PublicKey) Parameters() Parameters {
	if pk == nil {
		return Parameters{}
	}
	return pk.params
}

// ExportRaw returns a copy of the FIPS 205 public key (PK.seed || PK.root).
// The raw encoding does not include the parameter set or signature mode.
func (pk *PublicKey) ExportRaw() ([]byte, error) {
	raw := pk.rawBytes()
	if raw == nil {
		return nil, pqc.ErrInvalidKey
	}
	return slices.Clone(raw), nil
}

func (pk *PublicKey) rawBytes() []byte {
	if pk == nil || pk.rawLen == 0 {
		return nil
	}
	return sliceRange(pk.raw[:], 0, pk.rawLen)
}

// Equal reports whether x has the same public key bytes, parameters, and mode as pk.
func (pk *PublicKey) Equal(x crypto.PublicKey) bool {
	other, ok := x.(*PublicKey)
	return ok && pk != nil && other != nil && pk.rawLen != 0 && pk.params == other.params &&
		subtle.ConstantTimeCompare(pk.raw[:], other.raw[:]) == 1
}

// PrivateKey is a FIPS 205 SLH-DSA signing key. It must not be copied.
type PrivateKey struct {
	pub *PublicKey

	// Only SK.seed and SK.prf are secret. PK.seed and PK.root are in pub.
	secret    [2 * maxN / 8]atomic.Uint64
	destroyed atomic.Bool
	destroyMu sync.Mutex
}

// GenerateKey generates a fresh key with crypto/rand and binds it to p's mode.
func GenerateKey(p Parameters) (*PrivateKey, error) {
	return generateKey(p, nil)
}

// GenerateKeyWithRNG generates a fresh key using the required provider.
// The provider is not retained by the key.
func GenerateKeyWithRNG(p Parameters, provider rng.Provider) (*PrivateKey, error) {
	if provider == nil {
		return nil, pqc.ErrInvalidInput
	}
	return generateKey(p, provider)
}

func generateKey(p Parameters, provider rng.Provider) (*PrivateKey, error) {
	if err := p.Support(pqc.OpGenerateKey).Reason; err != nil {
		return nil, err
	}
	spec, _ := p.spec()
	var seed [3 * maxN]byte
	defer subtleext.ClearBytes(seed[:])
	input := sliceRange(seed[:], 0, 3*spec.n)
	if provider == nil {
		_, _ = rand.Read(input)
	} else if err := entropy.Fill(provider, input); err != nil {
		return nil, err
	}
	return p.deriveKey(spec, input), nil
}

// ImportSeed derives a keypair from the 3*n-byte seed SK.seed || SK.prf || PK.seed.
func (p Parameters) ImportSeed(seed []byte) (*PrivateKey, error) {
	if err := p.Support(pqc.OpImportSeed).Reason; err != nil {
		return nil, err
	}
	spec, _ := p.spec()
	if len(seed) != 3*spec.n {
		return nil, pqc.ErrInvalidKey
	}
	return p.deriveKey(spec, seed), nil
}

// ImportExpandedKey imports SK.seed || SK.prf || PK.seed || PK.root and verifies
// PK.root against SK.seed and PK.seed before returning a key.
func (p Parameters) ImportExpandedKey(raw []byte) (*PrivateKey, error) {
	if err := p.Support(pqc.OpImportExpandedKey).Reason; err != nil {
		return nil, err
	}
	spec, _ := p.spec()
	n := spec.n
	if len(raw) != 4*n {
		return nil, pqc.ErrInvalidKey
	}
	sk := p.deriveKey(spec, sliceRange(raw, 0, 3*n))
	if subtle.ConstantTimeCompare(sliceRange(sk.pub.raw[:], n, 2*n), sliceRange(raw, 3*n, len(raw))) != 1 {
		sk.Destroy()
		return nil, pqc.ErrInvalidKey
	}
	return sk, nil
}

func (p Parameters) deriveKey(spec paramSpec, seed []byte) *PrivateKey {
	n := spec.n
	var raw [maxSKSize]byte
	defer subtleext.ClearBytes(raw[:])
	pk := &PublicKey{params: p, rawLen: 2 * n}
	secretmem.Do(func() {
		keyGenInternal(spec, seed, raw[:], pk.raw[:])
	})
	sk := &PrivateKey{pub: pk}
	secret := sliceRange(raw[:], 0, 2*n)
	for i := range sk.secret {
		if len(secret) < 8 {
			break
		}
		sk.secret[i].Store(binary.LittleEndian.Uint64(secret))
		secret = secret[8:]
	}
	return sk
}

// Parameters returns the parameter set and signature mode of sk.
func (sk *PrivateKey) Parameters() Parameters { return sk.PublicKey().Parameters() }

// PublicKey returns the immutable verification key, even after Destroy.
func (sk *PrivateKey) PublicKey() *PublicKey {
	if sk == nil {
		return nil
	}
	return sk.pub
}

// Public returns the verification key as a crypto.PublicKey.
func (sk *PrivateKey) Public() crypto.PublicKey {
	if pk := sk.PublicKey(); pk != nil {
		return pk
	}
	return nil
}

func (sk *PrivateKey) livePublic() (*PublicKey, error) {
	if sk == nil {
		return nil, pqc.ErrInvalidKey
	}
	pk := sk.pub
	if pk == nil {
		return nil, pqc.ErrInvalidKey
	}
	if sk.destroyed.Load() {
		return nil, pqc.ErrKeyDestroyed
	}
	return pk, nil
}

// snapshotSecret copies SK.seed || SK.prf. The caller must clear dst on error.
func (sk *PrivateKey) snapshotSecret(dst []byte) error {
	if sk == nil {
		return pqc.ErrInvalidKey
	}
	if sk.destroyed.Load() {
		return pqc.ErrKeyDestroyed
	}
	for i := range sk.secret {
		if len(dst) < 8 {
			break
		}
		binary.LittleEndian.PutUint64(dst, sk.secret[i].Load())
		dst = dst[8:]
	}
	if sk.destroyed.Load() {
		return pqc.ErrKeyDestroyed
	}
	return nil
}

// ExportSeed returns a copy of SK.seed || SK.prf || PK.seed, without mode metadata.
func (sk *PrivateKey) ExportSeed() ([]byte, error) {
	var out [3 * maxN]byte
	return sk.export(out[:], false)
}

// ExportExpanded returns a copy of SK.seed || SK.prf || PK.seed || PK.root,
// without mode metadata.
func (sk *PrivateKey) ExportExpanded() ([]byte, error) {
	var out [maxSKSize]byte
	return sk.export(out[:], true)
}

func (sk *PrivateKey) export(dst []byte, expanded bool) ([]byte, error) {
	pk, err := sk.livePublic()
	if err != nil {
		return nil, err
	}
	secret := sliceRange(dst, 0, pk.rawLen)
	if err := sk.snapshotSecret(secret); err != nil {
		subtleext.ClearBytes(secret)
		return nil, err
	}
	pubLen := pk.rawLen / 2
	if expanded {
		pubLen = pk.rawLen
	}
	n := pk.rawLen + pubLen
	copy(sliceRange(dst, pk.rawLen, n), sliceRange(pk.raw[:], 0, pubLen))
	return slices.Clip(sliceRange(dst, 0, n)), nil
}

// Destroy prevents new private-key operations and wipes the original secret.
// It does not wait for operations that already obtained a private snapshot.
func (sk *PrivateKey) Destroy() {
	if sk == nil || sk.pub == nil {
		return
	}
	sk.destroyMu.Lock()
	defer sk.destroyMu.Unlock()
	if sk.destroyed.Load() {
		return
	}
	sk.destroyed.Store(true)
	subtleext.ClearAtomicU64(sk.secret[:])
}

// Equal reports whether x has the same live secret, public key, and mode as sk.
func (sk *PrivateKey) Equal(x crypto.PrivateKey) bool {
	other, ok := x.(*PrivateKey)
	if !ok || sk == nil || other == nil || !sk.pub.Equal(other.pub) {
		return false
	}
	if sk == other {
		_, err := sk.livePublic()
		return err == nil
	}
	var a, b [2 * maxN]byte
	defer subtleext.ClearBytes(a[:])
	defer subtleext.ClearBytes(b[:])
	n := sk.pub.rawLen
	aSecret, bSecret := sliceRange(a[:], 0, n), sliceRange(b[:], 0, n)
	return sk.snapshotSecret(aSecret) == nil && other.snapshotSecret(bSecret) == nil &&
		subtle.ConstantTimeCompare(aSecret, bSecret) == 1
}
