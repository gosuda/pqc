// Package frodo implements ISO/IEC 18033-2:2006/Amd 2:2026 FrodoKEM (640/976/1344,
// AES and SHAKE variants) using 4-row tiled matrix multiplication (< 32 KiB stack, 0 allocs/op).
package frodo

import (
	"crypto"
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

// PublicKey is an immutable FrodoKEM encapsulation key.
type PublicKey struct {
	params Parameters
	seedA  [lenSeedA]byte
	b      [maxN * nBar]uint16
	raw    [maxPKBytes]byte
	pkh    [32]byte
	ok     bool
}

func initFrodoPublicKey(params Parameters, encoding []byte, n, pkB int) (*PublicKey, error) {
	lenPKH := params.lenPKH
	if n <= 0 || n > maxN || pkB <= lenSeedA || pkB > maxPKBytes || len(encoding) != pkB || lenPKH <= 0 || lenPKH > 32 {
		return nil, pqc.ErrInvalidKey
	}
	pk := &PublicKey{params: params, ok: true}
	copy(pk.raw[:pkB], encoding)
	copy(pk.seedA[:], encoding[:lenSeedA])
	unpackMatrix(params, pk.b[:n*nBar], encoding[lenSeedA:pkB])
	frodoShake(params, pk.pkh[:lenPKH], pk.raw[:pkB])
	return pk, nil
}

// ImportPublicKey parses an ISO FrodoKEM public key (seedA || pack(B)).
func (params Parameters) ImportPublicKey(encoding []byte) (*PublicKey, error) {
	if !params.valid() {
		return nil, pqc.ErrInvalidInput
	}
	n, pkB, _, ok := validateFrodoPKLenCore(params.id, len(encoding))
	if !ok {
		return nil, pqc.ErrInvalidKey
	}
	return initFrodoPublicKey(params, encoding, n, pkB)
}

// Parameters returns the parameter set of pk.
func (pk *PublicKey) Parameters() Parameters {
	if pk == nil {
		return Parameters{}
	}
	return pk.params
}

// ExportRaw returns a fresh copy of the public key encoding.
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
	sharedKey = make([]byte, pk.params.lenSS)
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
	var muBuf [maxMu]byte
	var saltBuf [maxSalt]byte
	mu, salt := pk.params.encapRandomness(&muBuf, &saltBuf)
	defer subtleext.ClearBytes(mu)
	defer subtleext.ClearBytes(salt)
	if err := entropy.Fill(provider, mu); err != nil {
		return nil, nil, err
	}
	if err := entropy.Fill(provider, salt); err != nil {
		return nil, nil, err
	}
	sharedKey = make([]byte, pk.params.lenSS)
	ciphertext = make([]byte, pk.params.ctBytes)
	if !pk.encapsCore(sharedKey, ciphertext, mu, salt) {
		subtleext.ClearBytes(sharedKey)
		subtleext.ClearBytes(ciphertext)
		return nil, nil, pqc.ErrInvalidKey
	}
	return sharedKey, ciphertext, nil
}

// EncapsulateTo writes directly into non-overlapping exact-length output buffers.
func (pk *PublicKey) EncapsulateTo(sharedKey, ciphertext []byte) error {
	if err := pk.validateEncapBuffers(sharedKey, ciphertext); err != nil {
		return err
	}
	var muBuf [maxMu]byte
	var saltBuf [maxSalt]byte
	mu, salt := pk.params.encapRandomness(&muBuf, &saltBuf)
	_, _ = rand.Read(mu)
	_, _ = rand.Read(salt)
	ok := pk.encapsCore(sharedKey, ciphertext, mu, salt)
	subtleext.ClearBytes(mu)
	subtleext.ClearBytes(salt)
	if !ok {
		subtleext.ClearBytes(sharedKey)
		subtleext.ClearBytes(ciphertext)
		return pqc.ErrInvalidKey
	}
	return nil
}

// encapRandomness selects the ISO lengths for an initialized parameter set.
func (p Parameters) encapRandomness(mu *[maxMu]byte, salt *[maxSalt]byte) ([]byte, []byte) {
	switch p.lenMu {
	case 16:
		return mu[:16], salt[:32]
	case 24:
		return mu[:24], salt[:48]
	default: // FrodoKEM-1344
		return mu[:], salt[:]
	}
}

func (pk *PublicKey) validateEncapBuffers(sharedKey, ciphertext []byte) error {
	if pk == nil || !pk.ok {
		return pqc.ErrInvalidKey
	}
	if _, _, ok := validateFrodoEncapLensCore(pk.params.id, len(sharedKey), len(ciphertext)); !ok {
		return pqc.ErrShortBuffer
	}
	if slicealias.AnyOverlap(sharedKey, ciphertext) {
		return pqc.ErrInvalidInput
	}
	return nil
}

type encapSlices struct {
	ctSlice  []byte
	ssSlice  []byte
	mu       []byte
	salt     []byte
	seKSlice []byte
}

func (pk *PublicKey) encapsCore(sharedKey, ciphertext, mu, salt []byte) bool {
	fo, ok := computeFrodoFOPlanCore(pk.params.id)
	if !ok {
		return false
	}
	return pk.encapsCorePlan(fo, [4][]byte{sharedKey, ciphertext, mu, salt})
}

func (pk *PublicKey) encapsCorePlan(fo frodoFOPlan, ioBufs [4][]byte) bool {
	p := pk.params
	sharedKey, ciphertext, mu, salt := ioBufs[0], ioBufs[1], ioBufs[2], ioBufs[3]
	if !validFrodoEncapPlan(fo, len(sharedKey), len(ciphertext)) {
		return false
	}
	lenSE, lenSS, lenPKH := int(fo.LenSeedSE), int(fo.LenSS), int(fo.LenPKH)
	var seedSEAndK [maxSeedSE + 32]byte
	seKSlice, _, okSEK := takeBytes(seedSEAndK[:], lenSE+lenSS)
	pkhSlice, _, okPKH := takeBytes(pk.pkh[:], lenPKH)
	if !okSEK || !okPKH {
		return false
	}
	var ok bool
	secretmem.Do(func() {
		frodoShake(p, seKSlice, pkhSlice, mu, salt)
		ok = pk.encapsPackAndDerive(encapSlices{ctSlice: ciphertext, ssSlice: sharedKey, mu: mu, salt: salt, seKSlice: seKSlice})
		subtleext.ClearBytes(seKSlice)
	})
	return ok
}

func (pk *PublicKey) encapsPackAndDerive(in encapSlices) bool {
	p := pk.params
	ctLay, okCT := computeFrodoCTLayoutCore(p.id, len(in.ctSlice))
	n, lenSE, c1B, c2B := p.n, p.lenSeedSE, int(ctLay.C1End), int(ctLay.C2End-ctLay.C1End)
	sePart, kPart, okSE := takeBytes(in.seKSlice, lenSE)
	c1Dst, c2Dst, saltDst, okParts := splitEncapCTParts(in.ctSlice, c1B, c2B, len(in.salt))
	if !okCT || !okSE || !okParts || n <= 0 || n > maxN {
		return false
	}
	var bp [nBar][maxN]uint16
	var cMat [nBar * nBar]uint16
	if !pk.pkeEncrypt(&bp, &cMat, in.mu, sePart) {
		clear(bp[:])
		clear(cMat[:])
		return false
	}
	var bpFlat [nBar * maxN]uint16
	flattenNBarRows(&bpFlat, &bp, n)
	packMatrix(p, c1Dst, bpFlat[:nBar*n])
	packMatrix(p, c2Dst, cMat[:])
	copy(saltDst, in.salt)
	frodoShake(p, in.ssSlice, in.ctSlice, kPart)
	clear(bp[:])
	clear(bpFlat[:])
	clear(cMat[:])
	return true
}

func (pk *PublicKey) pkeEncrypt(bp *[nBar][maxN]uint16, cMat *[nBar * nBar]uint16, mu, seedSE []byte) bool {
	p := pk.params
	fo, ok := computeFrodoFOPlanCore(p.id)
	n := int(fo.N)
	totalBytes := int(fo.EncNoiseB)
	var noiseRaw [2 * (2*nBar*maxN + nBar*nBar)]byte
	if !ok || n <= 0 || n > maxN || totalBytes <= 0 || totalBytes > len(noiseRaw) {
		return false
	}
	dom := [1]byte{0x96}
	frodoShake(p, noiseRaw[:totalBytes], dom[:], seedSE)

	var sp, ep [nBar][maxN]uint16
	var epp [nBar * nBar]uint16
	rem := sampleNBarRows(p, &sp, noiseRaw[:totalBytes])
	rem = sampleNBarRows(p, &ep, rem)
	if len(rem) < 2*nBar*nBar {
		subtleext.ClearBytes(noiseRaw[:totalBytes])
		clear(sp[:])
		clear(ep[:])
		return false
	}
	sampleNoise(p, epp[:], rem[:2*nBar*nBar])

	gen := newATileGen(p, &pk.seedA)
	gen.mulAddSAPlusE(bp, &sp, &ep)
	var vMat, muMat [nBar * nBar]uint16
	mulSB(p, &vMat, &sp, &pk.b)
	encodeMu(p, &muMat, mu)
	for i := range nBar * nBar {
		cMat[i] = (vMat[i] + epp[i] + muMat[i]) & p.qMask
	}

	subtleext.ClearBytes(noiseRaw[:totalBytes])
	clear(sp[:])
	clear(ep[:])
	clear(epp[:])
	clear(vMat[:])
	clear(muMat[:])
	return true
}

// PrivateKey is an ISO FrodoKEM decapsulation key.
type PrivateKey struct {
	mu sync.RWMutex
	// +checklocks:mu
	destroyed bool
	params    Parameters
	// +checklocks:mu
	hasSeed bool
	// +checklocks:mu
	seed [112]byte
	// +checklocks:mu
	s [32]byte
	// +checklocks:mu
	sT [nBar][maxN]uint16
	// +checklocks:mu
	raw [maxSKBytes]byte
	pub *PublicKey
}

// GenerateKey generates a fresh random ISO FrodoKEM private key.
func GenerateKey(params Parameters) (*PrivateKey, error) {
	lay, ok := lookupFrodoParamLayoutCore(params.id)
	seedB := int(lay.SeedBytes)
	if !ok || seedB <= 0 || seedB > 112 {
		return nil, pqc.ErrInvalidInput
	}
	var seed [112]byte
	_, _ = rand.Read(seed[:seedB])
	sk, err := params.ImportSeed(seed[:seedB])
	subtleext.ClearBytes(seed[:])
	return sk, err
}

// GenerateKeyWithRNG generates a key using only provider for randomness.
func GenerateKeyWithRNG(params Parameters, provider rng.Provider) (*PrivateKey, error) {
	if !params.valid() {
		return nil, pqc.ErrInvalidInput
	}
	var buf [112]byte
	seed := params.seedRandomness(&buf)
	defer subtleext.ClearBytes(seed)
	if err := entropy.Fill(provider, seed); err != nil {
		return nil, err
	}
	return params.ImportSeed(seed)
}

// seedRandomness selects the ISO seed length for an initialized parameter set.
func (p Parameters) seedRandomness(buf *[112]byte) []byte {
	switch p.seedBytes {
	case 64:
		return buf[:64]
	case 88:
		return buf[:88]
	default: // FrodoKEM-1344
		return buf[:]
	}
}

func splitSeedParts(p Parameters, seed []byte) (sPart, seedSE, zPart []byte, ok bool) {
	sEnd, seEnd, zEnd, valid := validateFrodoSeedSplitCore(p.id, len(seed))
	if !valid || sEnd <= 0 || seEnd <= sEnd || seEnd > zEnd || zEnd != len(seed) {
		return nil, nil, nil, false
	}
	return seed[:sEnd], seed[sEnd:seEnd], seed[seEnd:zEnd], true
}

func sampleKeyGenNoise(p Parameters, sT *[nBar][maxN]uint16, eMat *[maxN * nBar]uint16, seedSE []byte) bool {
	fo, ok := computeFrodoFOPlanCore(p.id)
	n := int(fo.N)
	totalBytes := int(fo.KeyGenNoiseB)
	var noiseRaw [2 * 2 * nBar * maxN]byte
	if !ok || n <= 0 || n > maxN || totalBytes <= 0 || totalBytes > len(noiseRaw) {
		return false
	}
	dom := [1]byte{0x5F}
	frodoShake(p, noiseRaw[:totalBytes], dom[:], seedSE)
	rem := sampleNBarRows(p, sT, noiseRaw[:totalBytes])
	if len(rem) < n*nBar*2 {
		subtleext.ClearBytes(noiseRaw[:totalBytes])
		return false
	}
	sampleNoise(p, eMat[:n*nBar], rem[:n*nBar*2])
	subtleext.ClearBytes(noiseRaw[:totalBytes])
	return true
}

func buildPublicFromNoise(params Parameters, seedA [lenSeedA]byte, sT *[nBar][maxN]uint16, eMat *[maxN * nBar]uint16) *PublicKey {
	n, pkB, lenPKH := params.n, params.pkBytes, params.lenPKH
	if n <= 0 || n > maxN || pkB <= lenSeedA || pkB > maxPKBytes || lenPKH <= 0 || lenPKH > 32 {
		return nil
	}
	pub := &PublicKey{params: params, seedA: seedA, ok: true}
	gen := newATileGen(params, &seedA)
	gen.mulAddASPlusE(&pub.b, sT, eMat)
	copy(pub.raw[:lenSeedA], seedA[:])
	packMatrix(params, pub.raw[lenSeedA:pkB], pub.b[:n*nBar])
	frodoShake(params, pub.pkh[:lenPKH], pub.raw[:pkB])
	return pub
}

// ImportSeed derives a FrodoKEM keypair deterministically from (s || seedSE || z).
func (params Parameters) ImportSeed(seed []byte) (*PrivateKey, error) {
	if !params.valid() {
		return nil, pqc.ErrInvalidInput
	}
	sPart, seedSE, zPart, ok := splitSeedParts(params, seed)
	if !ok {
		return nil, pqc.ErrInvalidKey
	}
	var seedA [lenSeedA]byte
	var sT [nBar][maxN]uint16
	var eMat [maxN * nBar]uint16
	var raw [maxSKBytes]byte
	var pub *PublicKey
	var keyOK bool
	secretmem.Do(func() {
		frodoShake(params, seedA[:], zPart)
		if sampleKeyGenNoise(params, &sT, &eMat, seedSE) {
			pub = buildPublicFromNoise(params, seedA, &sT, &eMat)
			if pub != nil {
				keyOK = packSecretKey(params, raw[:], secretKeyParts{s: sPart, pkRaw: pub.raw[:], sT: &sT, pkh: pub.pkh[:]})
			}
		}
		clear(eMat[:])
	})
	if !keyOK || pub == nil {
		clear(sT[:])
		subtleext.ClearBytes(raw[:])
		return nil, pqc.ErrInvalidInput
	}
	var seedBuf [112]byte
	copy(seedBuf[:], seed)
	sk := &PrivateKey{params: params, hasSeed: true, seed: seedBuf, sT: sT, raw: raw, pub: pub}
	copy(sk.s[:], sPart)
	subtleext.ClearBytes(seedBuf[:])
	clear(sT[:])
	subtleext.ClearBytes(raw[:])
	return sk, nil
}

type secretKeyParts struct {
	s     []byte
	pkRaw []byte
	sT    *[nBar][maxN]uint16
	pkh   []byte
}

func packSecretKeyBytes(dst []byte, n int, skLay frodoSKLayout, parts secretKeyParts) bool {
	lenS, pkB, lenPKH := int(skLay.SEnd), int(skLay.PKEnd-skLay.SEnd), int(skLay.PKHEnd-skLay.STEnd)
	if n <= 0 || n > maxN || lenS <= 0 || pkB <= 0 || lenPKH <= 0 || len(dst) < lenS {
		return false
	}
	copy(dst[:lenS], parts.s)
	dst = dst[lenS:]
	if len(dst) < pkB {
		return false
	}
	copy(dst[:pkB], parts.pkRaw)
	dst = packSTMatrix(dst[pkB:], parts.sT, n)
	if len(dst) < lenPKH {
		return false
	}
	copy(dst[:lenPKH], parts.pkh)
	return true
}

func packSecretKey(p Parameters, dst []byte, parts secretKeyParts) bool {
	skLay, okSK := computeFrodoSKLayoutCore(p.id, len(dst))
	if !okSK {
		return false
	}
	return packSecretKeyBytes(dst, p.n, skLay, parts)
}

func takeSKHeaderParts(encoding []byte, lenS, pkB int) (sPart, pkEnc, rest []byte, ok bool) {
	var rem []byte
	sPart, rem, ok = takeBytes(encoding, lenS)
	if !ok {
		return nil, nil, nil, false
	}
	pkEnc, rest, ok = takeBytes(rem, pkB)
	return sPart, pkEnc, rest, ok
}

func splitSKHeader(params Parameters, encoding []byte) (sPart, pkEnc, rest []byte, ok bool) {
	skLay, okSK := computeFrodoSKLayoutCore(params.id, len(encoding))
	if !okSK || len(encoding) != int(skLay.PKHEnd) || params.skBytes > maxSKBytes {
		return nil, nil, nil, false
	}
	lenS, pkB := int(skLay.SEnd), int(skLay.PKEnd-skLay.SEnd)
	if lenS <= 0 || lenS > 32 || pkB <= 0 || params.lenPKH <= 0 || params.lenPKH > 32 {
		return nil, nil, nil, false
	}
	return takeSKHeaderParts(encoding, lenS, pkB)
}

// ImportExpandedKey parses an ISO expanded FrodoKEM private key (s || pk || S^T || pkh).
func (params Parameters) ImportExpandedKey(encoding []byte) (*PrivateKey, error) {
	if !params.valid() {
		return nil, pqc.ErrInvalidInput
	}
	sPart, pkEnc, rest, ok := splitSKHeader(params, encoding)
	if !ok {
		return nil, pqc.ErrInvalidKey
	}
	pub, err := params.ImportPublicKey(pkEnc)
	if err != nil {
		return nil, pqc.ErrInvalidKey
	}
	var sT [nBar][maxN]uint16
	defer clear(sT[:])
	var rem []byte
	var decoded bool
	secretmem.Do(func() {
		rem, decoded = unpackSTMatrix(&sT, rest, params.n)
	})
	lenPKH := params.lenPKH
	storedPKH, _, storedOK := takeBytes(rem, lenPKH)
	publicPKH, _, publicOK := takeBytes(pub.pkh[:], lenPKH)
	if !decoded || !storedOK || !publicOK || lenPKH == 0 || subtleext.EqualBytes(storedPKH, publicPKH) != 1 {
		return nil, pqc.ErrInvalidKey
	}
	sk := &PrivateKey{params: params, sT: sT, pub: pub}
	copy(sk.s[:], sPart)
	copy(sk.raw[:], encoding)
	return sk, nil
}

// Parameters returns the parameter set of sk.
func (sk *PrivateKey) Parameters() Parameters {
	if sk == nil {
		return Parameters{}
	}
	return sk.params
}

// PublicKey returns the immutable public key corresponding to sk.
func (sk *PrivateKey) PublicKey() *PublicKey {
	if sk == nil {
		return nil
	}
	return sk.pub
}

// ExportSeed returns a fresh copy of the key generation seed (s || seedSE || z), or pqc.ErrNoSeed if loaded from expanded bytes.
func (sk *PrivateKey) ExportSeed() ([]byte, error) {
	var out [112]byte
	return sk.exportSeed(&out)
}

func (sk *PrivateKey) exportSeed(dst *[112]byte) ([]byte, error) {
	if sk == nil {
		return nil, pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed {
		return nil, pqc.ErrKeyDestroyed
	}
	seedB := sk.params.seedBytes
	if sk.pub == nil || !sk.params.valid() || seedB <= 0 || seedB > len(sk.seed) {
		return nil, pqc.ErrInvalidKey
	}
	if !sk.hasSeed {
		return nil, pqc.ErrNoSeed
	}
	copy(dst[:seedB], sk.seed[:seedB])
	return dst[:seedB:seedB], nil
}

// ExportExpanded returns a fresh copy of the expanded ISO FrodoKEM private key.
func (sk *PrivateKey) ExportExpanded() ([]byte, error) {
	if sk == nil {
		return nil, pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed {
		return nil, pqc.ErrKeyDestroyed
	}
	skB := sk.params.skBytes
	if sk.pub == nil || skB <= 0 || skB > maxSKBytes {
		return nil, pqc.ErrInvalidKey
	}
	out := make([]byte, skB)
	copy(out, sk.raw[:skB])
	return out, nil
}

// Decapsulate recovers a shared secret from ciphertext.
func (sk *PrivateKey) Decapsulate(ciphertext []byte) ([]byte, error) {
	if sk == nil {
		return nil, pqc.ErrInvalidKey
	}
	ss := make([]byte, sk.params.lenSS)
	if err := sk.DecapsulateTo(ss, ciphertext); err != nil {
		subtleext.ClearBytes(ss)
		return nil, err
	}
	return ss, nil
}

// +checklocksread:sk.mu
func (sk *PrivateKey) validateDecap(sharedKey, ciphertext []byte) error {
	if sk.destroyed {
		return pqc.ErrKeyDestroyed
	}
	if sk.pub == nil || !sk.params.valid() {
		return pqc.ErrInvalidKey
	}
	ssOK, ctOK, _, _ := validateFrodoDecapLensCore(sk.params.id, len(sharedKey), len(ciphertext))
	if !ctOK {
		return pqc.ErrInvalidCiphertext
	}
	if !ssOK {
		return pqc.ErrShortBuffer
	}
	return nil
}

// DecapsulateTo writes the decapsulated shared secret into sharedKey in constant time.
func (sk *PrivateKey) DecapsulateTo(sharedKey, ciphertext []byte) error {
	if sk == nil {
		return pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if err := sk.validateDecap(sharedKey, ciphertext); err != nil {
		return err
	}
	ctB, lenSS := sk.params.ctBytes, sk.params.lenSS
	if ctB <= 0 || ctB > maxCTBytes || lenSS <= 0 || lenSS > 32 {
		return pqc.ErrInvalidKey
	}
	// Commit the shared key only after the core has read all ciphertext, even in place.
	sTLocal := sk.sT
	sLocal := sk.s

	var ssBuf [32]byte
	ssSlice := ssBuf[:lenSS]
	var okDecap bool
	secretmem.Do(func() {
		okDecap = sk.decapsCore(ssSlice, ciphertext, &sTLocal, &sLocal)
	})
	clear(sTLocal[:])
	subtleext.Clear32(&sLocal)
	if !okDecap {
		subtleext.Clear32(&ssBuf)
		subtleext.ClearBytes(sharedKey)
		return pqc.ErrInvalidKey
	}
	copy(sharedKey, ssSlice)
	subtleext.Clear32(&ssBuf)
	return nil
}

type frodoDecapFinalizeIn struct {
	ssOut   []byte
	ct      []byte
	muPrime []byte
	salt    []byte
	bp      *[nBar][maxN]uint16
	cMat    *[nBar * nBar]uint16
	sKey    *[32]byte
}

func (sk *PrivateKey) decapsFinalizeWithPlan(fo frodoFOPlan, in frodoDecapFinalizeIn) bool {
	p := sk.params
	if !validFrodoDecapPlan(fo, len(in.ssOut)) {
		return false
	}
	lenSE, lenSS, lenPKH := int(fo.LenSeedSE), int(fo.LenSS), int(fo.LenPKH)
	var seedSEAndK [maxSeedSE + 32]byte
	var kBar [32]byte
	if lenSS <= 0 || lenSS > len(kBar) {
		return false
	}
	ssOut, _, ok1 := takeBytes(in.ssOut, lenSS)
	seKSlice, _, ok2 := takeBytes(seedSEAndK[:], lenSE+lenSS)
	pkhSlice, _, ok3 := takeBytes(sk.pub.pkh[:], lenPKH)
	if !ok1 || !ok2 || !ok3 {
		return false
	}
	frodoShake(p, seKSlice, pkhSlice, in.muPrime, in.salt)
	sePart, kPart, ok := takeBytes(seKSlice, lenSE)
	if !ok {
		subtleext.ClearBytes(seedSEAndK[:])
		return false
	}

	var bpCheck [nBar][maxN]uint16
	var cCheck [nBar * nBar]uint16
	encOK := sk.pub.pkeEncrypt(&bpCheck, &cCheck, in.muPrime, sePart)
	if encOK {
		eq := ctEqualMatrices(ctMatPair{in.bp, &bpCheck, in.cMat, &cCheck}, p.n)
		frodoFOSelect(kBar[:lenSS], in.sKey[:lenSS], kPart, eq)
		frodoShake(p, ssOut, in.ct, kBar[:lenSS])
	}

	clear(bpCheck[:])
	clear(cCheck[:])
	subtleext.ClearBytes(seedSEAndK[:])
	subtleext.Clear32(&kBar)
	return encOK
}

func (sk *PrivateKey) decapsFinalize(in frodoDecapFinalizeIn) bool {
	fo, okFO := computeFrodoFOPlanCore(sk.params.id)
	if !okFO {
		return false
	}
	return sk.decapsFinalizeWithPlan(fo, in)
}

func (sk *PrivateKey) decapsCore(ssOut, ct []byte, sT *[nBar][maxN]uint16, sKey *[32]byte) bool {
	p := sk.params
	lenMu := p.lenMu
	if lenMu <= 0 || lenMu > maxMu {
		return false
	}
	var bp [nBar][maxN]uint16
	var cMat [nBar * nBar]uint16
	salt, ok := unpackCTParts(p, &bp, &cMat, ct)
	if !ok {
		clear(bp[:])
		clear(cMat[:])
		return false
	}
	var wMat, mMat [nBar * nBar]uint16
	mulBS(p, &wMat, &bp, sT)
	for i := range nBar * nBar {
		mMat[i] = (cMat[i] - wMat[i]) & p.qMask
	}
	var muPrime [maxMu]byte
	decodeMu(p, muPrime[:lenMu], &mMat)

	finOK := sk.decapsFinalize(frodoDecapFinalizeIn{
		ssOut: ssOut, ct: ct, muPrime: muPrime[:lenMu], salt: salt, bp: &bp, cMat: &cMat, sKey: sKey,
	})
	clear(bp[:])
	clear(cMat[:])
	clear(wMat[:])
	clear(mMat[:])
	subtleext.ClearBytes(muPrime[:])
	return finOK
}

// Destroy wipes private key material and marks sk unusable.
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
	subtleext.Clear32(&sk.s)
	for r := range nBar {
		subtleext.ClearU16(sk.sT[r][:])
	}
	subtleext.ClearBytes(sk.raw[:])
	sk.destroyed = true
}

func sameFrodoMeta(nA, nB int, idA, idB uint8) bool {
	return idA == idB && nA == nB && nA > 0 && nA <= maxSKBytes
}

// Equal compares two private keys in constant time without lock-order deadlocks.
func (sk *PrivateKey) Equal(x crypto.PrivateKey) bool {
	other, ok := x.(*PrivateKey)
	if !ok || sk == nil || other == nil {
		return false
	}
	if sk == other {
		return sk.isAlive()
	}
	var a, b [maxSKBytes]byte
	nA, idA, okA := sk.copyRawSnapshot(&a)
	nB, idB, okB := other.copyRawSnapshot(&b)
	eq := okA && okB && sameFrodoMeta(nA, nB, idA, idB) && subtleext.EqualBytes(a[:nA], b[:nB]) == 1
	subtleext.ClearBytes(a[:])
	subtleext.ClearBytes(b[:])
	return eq
}

func (sk *PrivateKey) isAlive() bool {
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	return !sk.destroyed && sk.pub != nil
}

func (sk *PrivateKey) copyRawSnapshot(dst *[maxSKBytes]byte) (int, uint8, bool) {
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	skB := sk.params.skBytes
	if sk.destroyed || sk.pub == nil || skB <= 0 || skB > maxSKBytes {
		return 0, 0, false
	}
	copy(dst[:skB], sk.raw[:skB])
	return skB, sk.params.id, true
}
