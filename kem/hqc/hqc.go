// Package hqc implements HQC-1, HQC-3, and HQC-5 per the HQC v5.1 (2026/11/09,
// reference v5.1.1, pre-FIPS 207) specification in constant-time Go.
//
// Security notice: Raw KEM operations encapsulate fresh uniform randomness only.
// Never pass arbitrary user bytes or raw encryption keys into HQC; use a cascaded
// KEM-DEM box (gosuda.org/pqc/suites) for message or key encryption.
package hqc

import (
	"crypto"
	"crypto/rand"
	"crypto/subtle"
	"encoding/binary"
	"sync"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/entropy"
	"gosuda.org/pqc/internal/keccak"
	"gosuda.org/pqc/internal/secretmem"
	"gosuda.org/pqc/internal/slicealias"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/rng"
)

const (
	// HQC v5.1 Table 2 & Table 3 SHA-3 domain separation bytes.
	domG byte = 0x00 // SHA3-512: G(H(ek) || m || salt || 0x00) -> K || theta
	domH byte = 0x01 // SHA3-256: H(ek || 0x01) -> H(ek)
	domI byte = 0x02 // SHA3-512: I(seed_PKE || 0x02) -> seed_dk || seed_ek
	domJ byte = 0x03 // SHA3-256: J(H(ek) || sigma || ct || 0x03) -> K_rej
)

func xofInitRaw(seed []byte) keccak.Sponge {
	xof := keccak.NewSHAKE256()
	xof.Write(seed)
	return xof
}

func xofInitKEM(seed []byte, kBytes byte) keccak.Sponge {
	xof := keccak.NewSHAKE256()
	xof.Write(seed)
	var d [1]byte
	d[0] = kBytes
	xof.Write(d[:])
	return xof
}

func sha3256WithDomain(out *[32]byte, dom byte, parts ...[]byte) {
	h := keccak.NewSHA3256()
	for _, pt := range parts {
		h.Write(pt)
	}
	var d [1]byte
	d[0] = dom
	h.Write(d[:])
	h.Read(out[:])
	h.Zeroize()
}

func sha3512WithDomain(out *[64]byte, dom byte, parts ...[]byte) {
	h := keccak.NewSHA3512()
	for _, pt := range parts {
		h.Write(pt)
	}
	var d [1]byte
	d[0] = dom
	h.Write(d[:])
	h.Read(out[:])
	h.Zeroize()
}

type pkeCiphertext struct {
	u    *[maxVecWords]uint64
	v    *[maxVecWords]uint64
	salt *[SaltSize]byte
}

type pkePubVecs struct {
	h *[maxVecWords]uint64
	s *[maxVecWords]uint64
}

func pkeEncryptTheta(p Parameters, ct pkeCiphertext, pub pkePubVecs, mTheta [2][]byte) {
	xof := xofInitRaw(mTheta[1])

	var r1, r2, e, tmp [maxVecWords]uint64
	sampleFixedWeightCT(p, &r2, &xof, p.wr)
	sampleFixedWeightCT(p, &e, &xof, p.we)
	sampleFixedWeightCT(p, &r1, &xof, p.wr)
	xof.Zeroize()

	gf2xMulMod(p, &tmp, pub.h, &r2)
	gf2xAdd(p, ct.u, &r1, &tmp)

	var cw [maxVecWords]uint64
	rmrsEncode(p, &cw, mTheta[0])
	gf2xMulMod(p, &tmp, pub.s, &r2)
	gf2xAdd(p, ct.v, &cw, &tmp)
	gf2xAdd(p, ct.v, ct.v, &e)

	subtleext.ClearU64(r1[:])
	subtleext.ClearU64(r2[:])
	subtleext.ClearU64(e[:])
	subtleext.ClearU64(tmp[:])
	subtleext.ClearU64(cw[:])
}

func pkeDecrypt(p Parameters, mOut []byte, y *[maxVecWords]uint64, ct pkeCiphertext) {
	var uy, diff [maxVecWords]uint64
	gf2xMulMod(p, &uy, ct.u, y)
	gf2xAdd(p, &diff, ct.v, &uy)
	rmrsDecode(p, mOut, &diff)
	subtleext.ClearU64(uy[:])
	subtleext.ClearU64(diff[:])
}

func packCiphertext(p Parameters, dst []byte, ct pkeCiphertext) bool {
	fo, ok := validateHQCFOLayoutCore(p.id, len(dst))
	vb, vWords := int(fo.UBytes), int(fo.VWords)
	if !ok || vb <= 0 || vWords <= 0 || vWords > maxVecWords || len(dst) < vb {
		return false
	}
	vecToBytes(p, dst[:vb], ct.u)
	rem := dst[vb:]
	for i := range vWords {
		if len(rem) < 8 {
			return false
		}
		binary.LittleEndian.PutUint64(rem[:8], ct.v[i])
		rem = rem[8:]
	}
	if len(rem) < SaltSize {
		return false
	}
	copy(rem[:SaltSize], ct.salt[:])
	return true
}

func unpackVWords(dst *[maxVecWords]uint64, rem []byte, vWords int) ([]byte, bool) {
	for i := range vWords {
		if len(rem) < 8 || i >= maxVecWords {
			return nil, false
		}
		dst[i] = binary.LittleEndian.Uint64(rem[:8])
		rem = rem[8:]
	}
	return rem, true
}

func unpackCiphertext(p Parameters, ct pkeCiphertext, raw []byte) bool {
	fo, ok := validateHQCFOLayoutCore(p.id, len(raw))
	nw, vb, vWords := p.vecWords, int(fo.UBytes), int(fo.VWords)
	if !ok || nw <= 0 || nw > maxVecWords || vb <= 0 || vWords <= 0 || len(raw) < vb {
		return false
	}
	bytesToVec(p, ct.u, raw[:vb])
	clear(ct.v[:nw])
	rem, okV := unpackVWords(ct.v, raw[vb:], vWords)
	if !okV || len(rem) < SaltSize {
		return false
	}
	copy(ct.salt[:], rem[:SaltSize])
	return true
}

// PublicKey is an immutable HQC v5.1 encapsulation key.
type PublicKey struct {
	params Parameters
	h      [maxVecWords]uint64
	s      [maxVecWords]uint64
	raw    [maxPKBytes]byte
	ekHash [32]byte
	ok     bool
}

// ImportPublicKey parses and validates an HQC v5.1 public key (seed_ek || s).
// Rejects non-canonical encodings where unused high bits in the final byte of s are non-zero.
func (params Parameters) ImportPublicKey(encoding []byte) (*PublicKey, error) {
	if !params.valid() {
		return nil, pqc.ErrInvalidInput
	}
	if len(encoding) == 0 {
		return nil, pqc.ErrInvalidKey
	}
	pkB, ok := validateHQCPKCanonicalCore(params.id, len(encoding), encoding[len(encoding)-1])
	if !ok || len(encoding) != pkB || pkB <= 32 || pkB > maxPKBytes {
		return nil, pqc.ErrInvalidKey
	}
	pk := &PublicKey{params: params, ok: true}
	copy(pk.raw[:pkB], encoding)
	bytesToVec(params, &pk.s, encoding[32:pkB])

	xof := xofInitRaw(encoding[:32])
	sampleUniformVec(params, &pk.h, &xof)
	xof.Zeroize()

	sha3256WithDomain(&pk.ekHash, domH, pk.raw[:pkB])
	return pk, nil
}

// Parameters returns the parameter set of pk.
func (pk *PublicKey) Parameters() Parameters {
	if pk == nil {
		return Parameters{}
	}
	return pk.params
}

// ExportRaw returns a fresh copy of the public key encoding, or nil if uninitialized.
//
//go:noinline
func (pk *PublicKey) ExportRaw() ([]byte, error) {
	if pk == nil || !pk.ok {
		return nil, pqc.ErrInvalidKey
	}
	pkB := pk.params.pkBytes
	if pkB <= 0 || pkB > maxPKBytes {
		return nil, pqc.ErrInvalidKey
	}
	src := pk.raw[:pkB]
	out := make([]byte, pkB)
	copy(out, src)
	return out, nil
}

// Equal reports whether pk and x represent the same public key.
func (pk *PublicKey) Equal(x crypto.PublicKey) bool {
	other, ok := x.(*PublicKey)
	if !ok || pk == nil || other == nil || !pk.ok || !other.ok {
		return false
	}
	pkB := pk.params.pkBytes
	if pk.params.id != other.params.id || pkB <= 0 || pkB > maxPKBytes {
		return false
	}
	return subtle.ConstantTimeCompare(pk.raw[:pkB], other.raw[:pkB]) == 1
}

// Encapsulate generates a fresh shared secret and ciphertext.
func (pk *PublicKey) Encapsulate() (sharedKey, ciphertext []byte, err error) {
	if pk == nil || !pk.ok {
		return nil, nil, pqc.ErrInvalidKey
	}
	sharedKey = make([]byte, SharedKeySize)
	ciphertext = make([]byte, pk.params.ctBytes)
	if err := pk.EncapsulateTo(sharedKey, ciphertext); err != nil {
		return nil, nil, err
	}
	return sharedKey, ciphertext, nil
}

// EncapsulateWithRNG encapsulates using only provider for randomness.
func (pk *PublicKey) EncapsulateWithRNG(provider rng.Provider) (sharedKey, ciphertext []byte, err error) {
	if pk == nil || !pk.ok {
		return nil, nil, pqc.ErrInvalidKey
	}
	var mBuf [maxK]byte
	var salt [SaltSize]byte
	m := pk.params.encapMessage(&mBuf)
	defer subtleext.ClearBytes(m)
	defer subtleext.ClearBytes(salt[:])
	if err := entropy.Fill(provider, m); err != nil {
		return nil, nil, err
	}
	if err := entropy.Fill(provider, salt[:]); err != nil {
		return nil, nil, err
	}
	sharedKey = make([]byte, SharedKeySize)
	ciphertext = make([]byte, pk.params.ctBytes)
	if !pk.encapsCore(sharedKey, ciphertext, m, &salt) {
		subtleext.ClearBytes(sharedKey)
		subtleext.ClearBytes(ciphertext)
		return nil, nil, pqc.ErrInvalidKey
	}
	return sharedKey, ciphertext, nil
}

// EncapsulateTo writes directly into non-overlapping exact-length output buffers.
func (pk *PublicKey) EncapsulateTo(sharedKey, ciphertext []byte) error {
	if pk == nil || !pk.ok {
		return pqc.ErrInvalidKey
	}
	_, _, ok := validateHQCEncapLensCore(pk.params.id, len(sharedKey), len(ciphertext))
	if !ok {
		return pqc.ErrShortBuffer
	}
	if slicealias.AnyOverlap(sharedKey, ciphertext) {
		return pqc.ErrInvalidInput
	}
	var mBuf [maxK]byte
	var salt [SaltSize]byte
	m := pk.params.encapMessage(&mBuf)
	_, _ = rand.Read(m)
	_, _ = rand.Read(salt[:])
	okEnc := pk.encapsCore(sharedKey, ciphertext, m, &salt)
	subtleext.ClearBytes(m)
	subtleext.ClearBytes(salt[:])
	if !okEnc {
		subtleext.ClearBytes(sharedKey)
		subtleext.ClearBytes(ciphertext)
		return pqc.ErrInvalidKey
	}
	return nil
}

// encapMessage selects the message length for an initialized parameter set.
func (p Parameters) encapMessage(m *[maxK]byte) []byte {
	switch p.k {
	case 16:
		return m[:16]
	case 24:
		return m[:24]
	default: // HQC-5
		return m[:]
	}
}

func (pk *PublicKey) encapsCore(sharedKey, ciphertext, m []byte, salt *[SaltSize]byte) bool {
	fo, ok := validateHQCFOLayoutCore(pk.params.id, len(ciphertext))
	ctB := int(fo.CTBytes)
	if !ok || ctB <= 0 || ctB > maxCTBytes || len(sharedKey) != SharedKeySize {
		return false
	}
	out := (*[SharedKeySize]byte)(sharedKey)
	var packOK bool
	secretmem.Do(func() {
		var kTheta [64]byte
		sha3512WithDomain(&kTheta, fo.DomG, pk.ekHash[:], m, salt[:])
		var theta [32]byte
		splitHQCKThetaCore(out, &theta, &kTheta)

		var u, v [maxVecWords]uint64
		ct := pkeCiphertext{u: &u, v: &v, salt: salt}
		pkeEncryptTheta(pk.params, ct, pkePubVecs{h: &pk.h, s: &pk.s}, [2][]byte{m, theta[:]})
		packOK = packCiphertext(pk.params, ciphertext, ct)

		subtleext.ClearBytes(kTheta[:])
		subtleext.Clear32(&theta)
		subtleext.ClearU64(u[:])
		subtleext.ClearU64(v[:])
	})
	return packOK
}

// PrivateKey is an HQC v5.1 decapsulation key (compressed 32B seed_KEM with cached
// expanded vectors).
type PrivateKey struct {
	mu sync.RWMutex
	// +checklocks:mu
	destroyed bool
	params    Parameters
	// +checklocks:mu
	seed [SeedSize]byte
	// +checklocks:mu
	seedDK [32]byte
	// +checklocks:mu
	sigma [maxK]byte
	// +checklocks:mu
	y   [maxVecWords]uint64
	pub *PublicKey // zeroize:public
}

// GenerateKey generates a fresh random HQC v5.1 private key.
func GenerateKey(params Parameters) (*PrivateKey, error) {
	if !params.valid() {
		return nil, pqc.ErrInvalidInput
	}
	var seed [SeedSize]byte
	_, _ = rand.Read(seed[:])
	sk, err := params.ImportSeed(seed[:])
	subtleext.Clear32(&seed)
	return sk, err
}

// GenerateKeyWithRNG generates a key using only provider for randomness.
func GenerateKeyWithRNG(params Parameters, provider rng.Provider) (*PrivateKey, error) {
	if !params.valid() {
		return nil, pqc.ErrInvalidInput
	}
	var seed [SeedSize]byte
	defer subtleext.Clear32(&seed)
	if err := entropy.Fill(provider, seed[:]); err != nil {
		return nil, err
	}
	return params.ImportSeed(seed[:])
}

type hqcDerivedMaterial struct {
	seedDK [32]byte
	sigma  [maxK]byte
	y      [maxVecWords]uint64
	pub    *PublicKey
}

func deriveHQCKeyMaterial(params Parameters, seed *[SeedSize]byte, out *hqcDerivedMaterial) bool {
	lay, ok := lookupHQCParamLayoutCore(params.id)
	k, pkB := int(lay.K), int(lay.PKBytes)
	if !ok || k <= 0 || k > maxK || pkB <= 32 || pkB > maxPKBytes {
		return false
	}
	xofKEM := xofInitKEM(seed[:], byte(k&0xFF))
	var kemOut [32 + maxK]byte
	xofKEM.Read(kemOut[:32+k])
	xofKEM.Zeroize()

	var seedPKE [32]byte
	copy(seedPKE[:], kemOut[:32])
	copy(out.sigma[:k], kemOut[32:32+k])
	subtleext.ClearBytes(kemOut[:])

	var pkeDerived [64]byte
	sha3512WithDomain(&pkeDerived, domI, seedPKE[:])
	var seedEK [32]byte
	copy(out.seedDK[:], pkeDerived[:32])
	copy(seedEK[:], pkeDerived[32:64])
	subtleext.Clear32(&seedPKE)
	subtleext.ClearBytes(pkeDerived[:])

	xofDK := xofInitRaw(out.seedDK[:])
	var x [maxVecWords]uint64
	sampleFixedWeightKeyGen(params, &out.y, &xofDK, params.w)
	sampleFixedWeightKeyGen(params, &x, &xofDK, params.w)
	xofDK.Zeroize()

	var h, hy, s [maxVecWords]uint64
	xofEK := xofInitRaw(seedEK[:])
	sampleUniformVec(params, &h, &xofEK)
	xofEK.Zeroize()

	gf2xMulMod(params, &hy, &h, &out.y)
	gf2xAdd(params, &s, &x, &hy)

	pub := &PublicKey{params: params, h: h, s: s, ok: true}
	copy(pub.raw[:32], seedEK[:])
	vecToBytes(params, pub.raw[32:pkB], &s)
	sha3256WithDomain(&pub.ekHash, domH, pub.raw[:pkB])
	out.pub = pub

	subtleext.Clear32(&seedEK)
	subtleext.ClearU64(x[:])
	subtleext.ClearU64(hy[:])
	return true
}

// ImportSeed derives an HQC v5.1 private key from a 32-byte seed_KEM (dk_KEM).
func (params Parameters) ImportSeed(seed []byte) (*PrivateKey, error) {
	if !params.valid() {
		return nil, pqc.ErrInvalidInput
	}
	k, pkB := params.k, params.pkBytes
	if len(seed) != SeedSize || k <= 0 || k > maxK || pkB <= 32 || pkB > maxPKBytes {
		return nil, pqc.ErrInvalidKey
	}
	var seedBuf [SeedSize]byte
	copy(seedBuf[:], seed)
	var mat hqcDerivedMaterial
	var ok bool
	secretmem.Do(func() {
		ok = deriveHQCKeyMaterial(params, &seedBuf, &mat)
	})
	if !ok || mat.pub == nil {
		subtleext.Clear32(&seedBuf)
		subtleext.Clear32(&mat.seedDK)
		subtleext.ClearBytes(mat.sigma[:])
		subtleext.ClearU64(mat.y[:])
		return nil, pqc.ErrInvalidKey
	}
	sk := &PrivateKey{
		params: params,
		seed:   seedBuf,
		seedDK: mat.seedDK,
		sigma:  mat.sigma,
		y:      mat.y,
		pub:    mat.pub,
	}
	subtleext.Clear32(&seedBuf)
	subtleext.Clear32(&mat.seedDK)
	subtleext.ClearBytes(mat.sigma[:])
	subtleext.ClearU64(mat.y[:])
	return sk, nil
}

// Parameters returns the parameter set of sk.
func (sk *PrivateKey) Parameters() Parameters {
	if sk == nil {
		return Parameters{}
	}
	return sk.params
}

// PublicKey returns the immutable encapsulation key corresponding to sk.
func (sk *PrivateKey) PublicKey() *PublicKey {
	if sk == nil {
		return nil
	}
	return sk.pub
}

// ExportSeed returns a fresh copy of the 32-byte compressed dk_KEM (seed_KEM).
func (sk *PrivateKey) ExportSeed() ([]byte, error) {
	out := make([]byte, SeedSize)
	if err := sk.seedTo(out); err != nil {
		return nil, err
	}
	return out, nil
}

// seedTo writes the 32-byte compressed dk_KEM (seed_KEM) into dst without allocating.
func (sk *PrivateKey) seedTo(dst []byte) error {
	if sk == nil {
		return pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed {
		return pqc.ErrKeyDestroyed
	}
	if sk.pub == nil || !sk.params.valid() {
		return pqc.ErrInvalidKey
	}
	if len(dst) != SeedSize {
		return pqc.ErrShortBuffer
	}
	copy(dst, sk.seed[:])
	return nil
}

// Decapsulate recovers a shared secret from ciphertext.
func (sk *PrivateKey) Decapsulate(ciphertext []byte) ([]byte, error) {
	if sk == nil {
		return nil, pqc.ErrInvalidKey
	}
	ss := make([]byte, SharedKeySize)
	if err := sk.DecapsulateTo(ss, ciphertext); err != nil {
		subtleext.ClearBytes(ss)
		return nil, err
	}
	return ss, nil
}

// +checklocksread:sk.mu
func (sk *PrivateKey) validateDecapInputs(sharedKey, ciphertext []byte) (int, error) {
	if sk.destroyed {
		return 0, pqc.ErrKeyDestroyed
	}
	if sk.pub == nil || !sk.params.valid() {
		return 0, pqc.ErrInvalidKey
	}
	ssOK, ctOK, ctB := validateHQCDecapLensCore(sk.params.id, len(sharedKey), len(ciphertext))
	if !ctOK {
		return 0, pqc.ErrInvalidCiphertext
	}
	if !ssOK {
		return 0, pqc.ErrShortBuffer
	}
	if ctB <= 0 || ctB > maxCTBytes || len(ciphertext) != ctB {
		return 0, pqc.ErrInvalidKey
	}
	return ctB, nil
}

// DecapsulateTo writes the decapsulated shared secret into sharedKey in constant time.
func (sk *PrivateKey) DecapsulateTo(sharedKey, ciphertext []byte) error {
	if sk == nil {
		return pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	ctB, err := sk.validateDecapInputs(sharedKey, ciphertext)
	if err != nil {
		return err
	}
	if ctB <= 0 || ctB > maxCTBytes || len(ciphertext) != ctB {
		return pqc.ErrInvalidKey
	}
	// Commit the shared key only after the core has read all ciphertext, even in place.
	yLocal := sk.y
	sigmaLocal := sk.sigma

	var ssBuf [SharedKeySize]byte
	var okDecap bool
	secretmem.Do(func() {
		okDecap = sk.decapsCore(&ssBuf, ciphertext, &yLocal, &sigmaLocal)
	})
	subtleext.ClearU64(yLocal[:])
	subtleext.ClearBytes(sigmaLocal[:])
	if !okDecap {
		subtleext.Clear32(&ssBuf)
		subtleext.ClearBytes(sharedKey)
		return pqc.ErrInvalidKey
	}
	copy(sharedKey, ssBuf[:])
	subtleext.Clear32(&ssBuf)
	return nil
}

//ct:strict
//go:noinline
func hqcFOSelect(out, kRej, kOK *[SharedKeySize]byte, ctOK uint8) {
	mask := subtleext.SelectMaskU8(ctOK)
	inv := ^mask
	for i := range 32 { // ct:public-loop
		out[i] = (kOK[i] & mask) | (kRej[i] & inv)
	}
}

func (sk *PrivateKey) decapsCore(out *[SharedKeySize]byte, ct []byte, y *[maxVecWords]uint64, sigma *[maxK]byte) bool {
	p := sk.params
	fo, ok := validateHQCFOLayoutCore(p.id, len(ct))
	k, ctB := int(fo.K), int(fo.CTBytes)
	if !ok || k <= 0 || k > maxK || ctB <= 0 || ctB > maxCTBytes || len(ct) < ctB {
		return false
	}
	var u, v [maxVecWords]uint64
	var salt [SaltSize]byte
	ctParts := pkeCiphertext{u: &u, v: &v, salt: &salt}
	if !unpackCiphertext(p, ctParts, ct) {
		subtleext.ClearU64(u[:])
		subtleext.ClearU64(v[:])
		subtleext.ClearBytes(salt[:])
		return false
	}

	var mPrime [maxK]byte
	pkeDecrypt(p, mPrime[:k], y, ctParts)

	var kTheta [64]byte
	sha3512WithDomain(&kTheta, fo.DomG, sk.pub.ekHash[:], mPrime[:k], salt[:])
	var kOK, theta, kRej [32]byte
	splitHQCKThetaCore(&kOK, &theta, &kTheta)

	var uCheck, vCheck [maxVecWords]uint64
	ctCheckParts := pkeCiphertext{u: &uCheck, v: &vCheck, salt: &salt}
	pkeEncryptTheta(p, ctCheckParts, pkePubVecs{h: &sk.pub.h, s: &sk.pub.s}, [2][]byte{mPrime[:k], theta[:]})
	var ctCheck [maxCTBytes]byte
	packOK := packCiphertext(p, ctCheck[:ctB], ctCheckParts)
	if packOK {
		ctOK := subtleext.EqualBytes(ctCheck[:ctB], ct)
		sha3256WithDomain(&kRej, fo.DomJ, sk.pub.ekHash[:], sigma[:k], ct)
		hqcFOSelect(out, &kRej, &kOK, ctOK)
	}

	subtleext.ClearU64(u[:])
	subtleext.ClearU64(v[:])
	subtleext.ClearU64(uCheck[:])
	subtleext.ClearU64(vCheck[:])
	subtleext.ClearBytes(mPrime[:])
	subtleext.ClearBytes(kTheta[:])
	subtleext.Clear32(&kOK)
	subtleext.Clear32(&theta)
	subtleext.Clear32(&kRej)
	subtleext.ClearBytes(ctCheck[:ctB])
	subtleext.ClearBytes(salt[:])
	return packOK
}

// Destroy wipes all private key material and marks sk unusable. Repeated calls are idempotent.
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
	subtleext.Clear32(&sk.seed)
	subtleext.Clear32(&sk.seedDK)
	subtleext.ClearBytes(sk.sigma[:])
	subtleext.ClearU64(sk.y[:])
	sk.destroyed = true
}

// Equal compares two private keys in constant time without lock-order deadlocks.
func (sk *PrivateKey) Equal(x crypto.PrivateKey) bool {
	other, ok := x.(*PrivateKey)
	if !ok || sk == nil || other == nil {
		return false
	}
	if sk == other {
		sk.mu.RLock()
		alive := !sk.destroyed && sk.pub != nil
		sk.mu.RUnlock()
		return alive
	}
	var a, b [SeedSize]byte
	idA, okA := sk.copySeedSnapshot(&a)
	idB, okB := other.copySeedSnapshot(&b)
	eq := okA && okB && idA == idB && subtleext.Equal32(&a, &b) == 1
	subtleext.Clear32(&a)
	subtleext.Clear32(&b)
	return eq
}

func (sk *PrivateKey) copySeedSnapshot(dst *[SeedSize]byte) (uint8, bool) {
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed || sk.pub == nil {
		return 0, false
	}
	*dst = sk.seed
	return sk.params.id, true
}
