// Package hqc implements HQC-128, HQC-192, and HQC-256 per the NIST 2025 v5.x
// (FIPS 207 draft) specification in constant-time Go.
//
// All parameter constructors carry the permanent Draft2025 epoch suffix until FIPS 207
// finalization so future wire changes can be introduced non-breakingly.
package hqc

import (
	"crypto"
	"crypto/rand"
	"crypto/subtle"
	"encoding/binary"
	"sync"

	"gosuda.org/pqc"
	"gosuda.org/pqc/conservative/internal/keccak"
	"gosuda.org/pqc/conservative/internal/kemdet"
	"gosuda.org/pqc/conservative/internal/secretmem"
	"gosuda.org/pqc/conservative/internal/subtleext"
)

const (
	// HQC 2025 v5.0 Table 1 SHA3/SHAKE domain separation bytes.
	domG   byte = 0x00 // SHA3-512: G(ekHash || m || salt || 0x00) -> K || theta
	domH   byte = 0x01 // SHA3-256: H(ek || 0x01) -> ekHash
	domI   byte = 0x02 // SHA3-512: I(seed_PKE || 0x02) -> seed_dk || seed_ek
	domJ   byte = 0x03 // SHA3-256: J(ekHash || sigma || ct || 0x03) -> K_rej
	domXOF byte = 0x01 // SHAKE256 PRG/XOF domain byte
)

func shakeWithDomain(out []byte, dom byte, parts ...[]byte) {
	xof := keccak.NewSHAKE256()
	for _, pt := range parts {
		xof.Write(pt)
	}
	var d [1]byte
	d[0] = dom
	xof.Write(d[:])
	xof.Read(out)
	xof.Zeroize()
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
	xof := keccak.NewSHAKE256()
	xof.Write(mTheta[1])
	var d [1]byte
	d[0] = domXOF
	xof.Write(d[:])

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

func packCiphertext(p Parameters, dst []byte, ct pkeCiphertext) {
	vb, vB := p.vecBytes, p.vBytes
	vWords := vB >> 3
	if vb <= 0 || vB <= 0 || vWords > maxVecWords || len(dst) < vb {
		return
	}
	vecToBytes(p, dst[:vb], ct.u)
	rem := dst[vb:]
	for i := range vWords {
		if len(rem) >= 8 {
			binary.LittleEndian.PutUint64(rem[:8], ct.v[i])
			rem = rem[8:]
		}
	}
	if len(rem) >= SaltSize {
		copy(rem[:SaltSize], ct.salt[:])
	}
}

func unpackVWords(dst *[maxVecWords]uint64, rem []byte, vWords int) []byte {
	for i := range vWords {
		if len(rem) < 8 || i >= maxVecWords {
			break
		}
		dst[i] = binary.LittleEndian.Uint64(rem[:8])
		rem = rem[8:]
	}
	return rem
}

func unpackCiphertext(p Parameters, ct pkeCiphertext, raw []byte) {
	nw, vb, vB := p.vecWords, p.vecBytes, p.vBytes
	if nw <= 0 || nw > maxVecWords || vb <= 0 || vB <= 0 || len(raw) < vb {
		return
	}
	bytesToVec(p, ct.u, raw[:vb])
	clear(ct.v[:nw])
	rem := unpackVWords(ct.v, raw[vb:], vB>>3)
	if len(rem) >= SaltSize {
		copy(ct.salt[:], rem[:SaltSize])
	}
}

// PublicKey is an immutable HQC-Draft2025 encapsulation key implementing crypto.Encapsulator.
type PublicKey struct {
	params Parameters
	h      [maxVecWords]uint64
	s      [maxVecWords]uint64
	raw    [maxPKBytes]byte
	ekHash [32]byte
	ok     bool
}

// NewPublicKey parses and validates an HQC 2025 v5.x public key (seed_ek || s).
func NewPublicKey(params Parameters, encoding []byte) (*PublicKey, error) {
	if !params.valid() {
		return nil, pqc.ErrInvalidInput
	}
	pkB := params.pkBytes
	if len(encoding) != pkB || pkB <= 32 || pkB > maxPKBytes {
		return nil, pqc.ErrInvalidKey
	}
	unusedBits := uint8((params.vecBytes*8 - params.n) & 7)
	if unusedBits > 0 {
		mask := byte(0xFF) << (8 - unusedBits)
		if encoding[pkB-1]&mask != 0 {
			return nil, pqc.ErrInvalidKey
		}
	}
	pk := &PublicKey{params: params, ok: true}
	copy(pk.raw[:pkB], encoding)
	bytesToVec(params, &pk.s, encoding[32:pkB])

	xof := keccak.NewSHAKE256()
	xof.Write(encoding[:32])
	var d [1]byte
	d[0] = domXOF
	xof.Write(d[:])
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

// Bytes returns a fresh copy of the public key encoding.
//
//go:noinline
func (pk *PublicKey) Bytes() []byte {
	if pk == nil || !pk.ok {
		return nil
	}
	pkB := pk.params.pkBytes
	if pkB <= 0 || pkB > maxPKBytes {
		return nil
	}
	src := pk.raw[:pkB]
	out := make([]byte, pkB)
	copy(out, src)
	return out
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

// Encapsulate implements crypto.Encapsulator, returning (sharedKey, ciphertext).
func (pk *PublicKey) Encapsulate() (sharedKey, ciphertext []byte) {
	if pk == nil || !pk.ok {
		panic("pqc: uninitialized public key")
	}
	ss := make([]byte, SharedKeySize)
	ct := make([]byte, pk.params.ctBytes)
	if err := pk.EncapsulateTo(ss, ct); err != nil {
		panic(err)
	}
	return ss, ct
}

// EncapsulateTo writes the shared secret and ciphertext into caller-supplied exact-length buffers.
func (pk *PublicKey) EncapsulateTo(sharedKey, ciphertext []byte) error {
	if pk == nil || !pk.ok {
		panic("pqc: uninitialized public key")
	}
	k := pk.params.k
	if len(sharedKey) != SharedKeySize || len(ciphertext) != pk.params.ctBytes || k <= 0 || k > maxK {
		return pqc.ErrShortBuffer
	}
	var m [maxK]byte
	var salt [SaltSize]byte
	_, _ = rand.Read(m[:k])
	_, _ = rand.Read(salt[:])
	pk.encapsCore(sharedKey, ciphertext, m[:k], &salt)
	subtleext.ClearBytes(m[:])
	subtleext.ClearBytes(salt[:])
	return nil
}

// EncapsulateWithSeed implements conservative/internal/kemdet.Encapsulator for KATs.
func (pk *PublicKey) EncapsulateWithSeed(_ kemdet.Token, seed []byte) (sharedKey, ciphertext []byte, err error) {
	if pk == nil || !pk.ok {
		return nil, nil, pqc.ErrInvalidKey
	}
	k := pk.params.k
	if len(seed) != EncapsSeedSize || k <= 0 || k > maxK {
		return nil, nil, pqc.ErrInvalidInput
	}
	var salt [SaltSize]byte
	copy(salt[:], seed[32:48])
	ss := make([]byte, SharedKeySize)
	ct := make([]byte, pk.params.ctBytes)
	pk.encapsCore(ss, ct, seed[:k], &salt)
	subtleext.ClearBytes(salt[:])
	return ss, ct, nil
}

func (pk *PublicKey) encapsCore(sharedKey, ciphertext, m []byte, salt *[SaltSize]byte) {
	ctB := pk.params.ctBytes
	if ctB <= 0 || ctB > maxCTBytes {
		return
	}
	var ssBuf [SharedKeySize]byte
	var ctBuf [maxCTBytes]byte
	ctSlice := ctBuf[:ctB]
	secretmem.Do(func() {
		var kTheta [64]byte
		sha3512WithDomain(&kTheta, domG, pk.ekHash[:], m, salt[:])
		var theta [32]byte
		copy(ssBuf[:], kTheta[:32])
		copy(theta[:], kTheta[32:64])

		var u, v [maxVecWords]uint64
		ct := pkeCiphertext{u: &u, v: &v, salt: salt}
		pkeEncryptTheta(pk.params, ct, pkePubVecs{h: &pk.h, s: &pk.s}, [2][]byte{m, theta[:]})
		packCiphertext(pk.params, ctSlice, ct)

		subtleext.ClearBytes(kTheta[:])
		subtleext.Clear32(&theta)
		subtleext.ClearU64(u[:])
		subtleext.ClearU64(v[:])
	})
	copy(ciphertext, ctSlice)
	copy(sharedKey, ssBuf[:])
	subtleext.Clear32(&ssBuf)
	subtleext.ClearBytes(ctSlice)
}

// PrivateKey is an HQC-Draft2025 decapsulation key implementing crypto.Decapsulator.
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
	pub *PublicKey
}

// GenerateKey generates a fresh random HQC-Draft2025 private key.
func GenerateKey(params Parameters) (*PrivateKey, error) {
	if !params.valid() {
		return nil, pqc.ErrInvalidInput
	}
	var seed [SeedSize]byte
	_, _ = rand.Read(seed[:])
	sk, err := NewPrivateKey(params, seed[:])
	subtleext.Clear32(&seed)
	return sk, err
}

type hqcDerivedMaterial struct {
	seedDK [32]byte
	sigma  [maxK]byte
	y      [maxVecWords]uint64
	pub    *PublicKey
}

func deriveHQCKeyMaterial(params Parameters, seed *[SeedSize]byte, out *hqcDerivedMaterial) {
	k, pkB := params.k, params.pkBytes
	if k <= 0 || k > maxK || pkB <= 32 || pkB > maxPKBytes {
		return
	}
	var kemOut [32 + maxK]byte
	shakeWithDomain(kemOut[:32+k], domXOF, seed[:])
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

	xofDK := keccak.NewSHAKE256()
	xofDK.Write(out.seedDK[:])
	var d [1]byte
	d[0] = domXOF
	xofDK.Write(d[:])

	var x [maxVecWords]uint64
	sampleFixedWeightKeyGen(params, &out.y, &xofDK, params.w)
	sampleFixedWeightKeyGen(params, &x, &xofDK, params.w)
	xofDK.Zeroize()

	var h, hy, s [maxVecWords]uint64
	xofEK := keccak.NewSHAKE256()
	xofEK.Write(seedEK[:])
	xofEK.Write(d[:])
	sampleUniformVec(params, &h, &xofEK)
	xofEK.Zeroize()

	gf2xMulMod(params, &hy, &h, &out.y)
	gf2xAdd(params, &s, &x, &hy)

	pub := &PublicKey{params: params, h: h, s: s, ok: true}
	copy(pub.raw[:32], seedEK[:])
	vecToBytes(params, pub.raw[32:pkB], &s)
	sha3256WithDomain(&pub.ekHash, domH, pub.raw[:pkB])
	out.pub = pub

	subtleext.ClearU64(x[:])
	subtleext.ClearU64(hy[:])
}

// NewPrivateKey derives an HQC 2025 v5.0 private key from a 32-byte seed_KEM.
func NewPrivateKey(params Parameters, seed []byte) (*PrivateKey, error) {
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
	secretmem.Do(func() {
		deriveHQCKeyMaterial(params, &seedBuf, &mat)
	})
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

func takeBytes(s []byte, n int) (head, tail []byte, ok bool) {
	if n < 0 || len(s) < n {
		return nil, nil, false
	}
	return s[:n], s[n:], true
}

func splitExpandedHQC(p Parameters, enc []byte) (ek, seedDK, sigma, seedKEM []byte, ok bool) {
	var rem []byte
	var ok1, ok2, ok3, ok4 bool
	ek, rem, ok1 = takeBytes(enc, p.pkBytes)
	seedDK, rem, ok2 = takeBytes(rem, 32)
	sigma, rem, ok3 = takeBytes(rem, p.k)
	seedKEM, rem, ok4 = takeBytes(rem, SeedSize)
	return ek, seedDK, sigma, seedKEM, ok1 && ok2 && ok3 && ok4 && len(rem) == 0
}

func (sk *PrivateKey) matchesExpanded(ek, seedDK, sigma []byte) bool {
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	k, pkB := sk.params.k, sk.params.pkBytes
	if sk.destroyed || sk.pub == nil || k <= 0 || k > maxK || pkB <= 32 || pkB > maxPKBytes {
		return false
	}
	ekOK := subtleext.EqualBytes(sk.pub.raw[:pkB], ek)
	dkOK := subtleext.EqualBytes(sk.seedDK[:], seedDK)
	sigOK := subtleext.EqualBytes(sk.sigma[:k], sigma)
	return (ekOK & dkOK & sigOK) == 1
}

// NewPrivateKeyFromExpanded parses and validates an HQC 2025 v5.0 expanded private key
// laid out as ek (pkBytes) || seed_dk (32B) || sigma (k B) || seed_KEM (32B).
func NewPrivateKeyFromExpanded(params Parameters, encoding []byte) (*PrivateKey, error) {
	if !params.valid() {
		return nil, pqc.ErrInvalidInput
	}
	if len(encoding) != params.skBytes {
		return nil, pqc.ErrInvalidKey
	}
	ek, seedDK, sigma, seedKEM, ok := splitExpandedHQC(params, encoding)
	if !ok {
		return nil, pqc.ErrInvalidKey
	}
	sk, err := NewPrivateKey(params, seedKEM)
	if err != nil {
		return nil, pqc.ErrInvalidKey
	}
	if !sk.matchesExpanded(ek, seedDK, sigma) {
		sk.Destroy()
		return nil, pqc.ErrInvalidKey
	}
	return sk, nil
}

// +checklocksread:sk.mu
func (sk *PrivateKey) packExpandedLocked(k, pkB, skB int) []byte {
	if !validExpandedParams(sk.params) {
		return nil
	}
	pkRaw, _, okPK := takeBytes(sk.pub.raw[:], pkB)
	sigRaw, _, okSig := takeBytes(sk.sigma[:], k)
	if !okPK || !okSig {
		return nil
	}
	out := make([]byte, 0, skB)
	out = append(out, pkRaw...)
	out = append(out, sk.seedDK[:]...)
	out = append(out, sigRaw...)
	out = append(out, sk.seed[:]...)
	return out
}

func validExpandedParams(p Parameters) bool {
	return p.k > 0 && p.k <= maxK && p.pkBytes > 32 && p.pkBytes <= maxPKBytes && p.skBytes > 0 && p.skBytes <= maxSKBytes
}

// ExpandedBytes returns a fresh copy of the expanded HQC private key
// (ek || seed_dk || sigma || seed_KEM), or nil if destroyed.
func (sk *PrivateKey) ExpandedBytes() []byte {
	if sk == nil {
		return nil
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed || sk.pub == nil || !validExpandedParams(sk.params) {
		return nil
	}
	return sk.packExpandedLocked(sk.params.k, sk.params.pkBytes, sk.params.skBytes)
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

// Encapsulator implements crypto.Decapsulator.
func (sk *PrivateKey) Encapsulator() crypto.Encapsulator {
	if sk == nil || sk.pub == nil {
		return nil
	}
	return sk.pub
}

// Bytes returns a fresh copy of the 32-byte seed_KEM, or nil if destroyed.
func (sk *PrivateKey) Bytes() []byte {
	if sk == nil {
		return nil
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed || sk.pub == nil {
		return nil
	}
	out := make([]byte, SeedSize)
	copy(out, sk.seed[:])
	return out
}

// Decapsulate implements crypto.Decapsulator.
func (sk *PrivateKey) Decapsulate(ciphertext []byte) ([]byte, error) {
	if sk == nil {
		return nil, pqc.ErrInvalidKey
	}
	ss := make([]byte, SharedKeySize)
	if err := sk.DecapsulateTo(ss, ciphertext); err != nil {
		return nil, err
	}
	return ss, nil
}

// DecapsulateTo writes the decapsulated shared secret into sharedKey in constant time.
func (sk *PrivateKey) DecapsulateTo(sharedKey, ciphertext []byte) error {
	if sk == nil {
		return pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed {
		return pqc.ErrKeyDestroyed
	}
	ctB := sk.params.ctBytes
	if sk.pub == nil || !sk.params.valid() || ctB <= 0 || ctB > maxCTBytes {
		return pqc.ErrInvalidKey
	}
	if len(ciphertext) != ctB {
		return pqc.ErrInvalidCiphertext
	}
	if len(sharedKey) != SharedKeySize {
		return pqc.ErrShortBuffer
	}
	var ctLocal [maxCTBytes]byte
	copy(ctLocal[:ctB], ciphertext)
	ctIn := ctLocal[:ctB]
	yLocal := sk.y
	sigmaLocal := sk.sigma

	var ssBuf [SharedKeySize]byte
	secretmem.Do(func() {
		sk.decapsCore(&ssBuf, ctIn, &yLocal, &sigmaLocal)
	})
	copy(sharedKey, ssBuf[:])
	subtleext.ClearU64(yLocal[:])
	subtleext.ClearBytes(sigmaLocal[:])
	subtleext.Clear32(&ssBuf)
	subtleext.ClearBytes(ctLocal[:])
	return nil
}

func (sk *PrivateKey) decapsCore(out *[SharedKeySize]byte, ct []byte, y *[maxVecWords]uint64, sigma *[maxK]byte) {
	p := sk.params
	k, ctB := p.k, p.ctBytes
	if k <= 0 || k > maxK || ctB <= 0 || ctB > maxCTBytes || len(ct) < ctB {
		return
	}
	var u, v [maxVecWords]uint64
	var salt [SaltSize]byte
	ctParts := pkeCiphertext{u: &u, v: &v, salt: &salt}
	unpackCiphertext(p, ctParts, ct)

	var mPrime [maxK]byte
	pkeDecrypt(p, mPrime[:k], y, ctParts)

	var kTheta [64]byte
	sha3512WithDomain(&kTheta, domG, sk.pub.ekHash[:], mPrime[:k], salt[:])
	var kOK, theta, kRej [32]byte
	copy(kOK[:], kTheta[:32])
	copy(theta[:], kTheta[32:64])

	var uCheck, vCheck [maxVecWords]uint64
	ctCheckParts := pkeCiphertext{u: &uCheck, v: &vCheck, salt: &salt}
	pkeEncryptTheta(p, ctCheckParts, pkePubVecs{h: &sk.pub.h, s: &sk.pub.s}, [2][]byte{mPrime[:k], theta[:]})
	var ctCheck [maxCTBytes]byte
	packCiphertext(p, ctCheck[:ctB], ctCheckParts)
	ctOK := subtleext.EqualBytes(ctCheck[:ctB], ct)

	sha3256WithDomain(&kRej, domJ, sk.pub.ekHash[:], sigma[:k], ct)

	*out = kRej
	subtleext.Copy32(ctOK, out, &kOK)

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
}

// Destroy wipes all private key material and marks sk unusable. Repeated calls are idempotent.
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
