// Package frodo implements ISO/IEC 18033-2:2006/Amd 2:2026 FrodoKEM (640/976/1344,
// AES and SHAKE variants) using 4-row tiled matrix multiplication (< 32 KiB stack, 0 allocs/op).
package frodo

import (
	"crypto"
	"crypto/rand"
	"crypto/subtle"
	"encoding/binary"
	"sync"

	"gosuda.org/pqc"
	"gosuda.org/pqc/conservative/internal/secretmem"
	"gosuda.org/pqc/conservative/internal/slicealias"
	"gosuda.org/pqc/conservative/internal/subtleext"
)

// PublicKey is an immutable FrodoKEM encapsulation key implementing crypto.Encapsulator.
type PublicKey struct {
	params Parameters
	seedA  [lenSeedA]byte
	b      [maxN * nBar]uint16
	raw    [maxPKBytes]byte
	pkh    [32]byte
	ok     bool
}

// NewPublicKey parses an ISO FrodoKEM public key (seedA || pack(B)).
func NewPublicKey(params Parameters, encoding []byte) (*PublicKey, error) {
	if !params.valid() {
		return nil, pqc.ErrInvalidInput
	}
	n, pkB, lenPKH := params.n, params.pkBytes, params.lenPKH
	if len(encoding) != pkB || n <= 0 || n > maxN || pkB <= lenSeedA || pkB > maxPKBytes || lenPKH <= 0 || lenPKH > 32 {
		return nil, pqc.ErrInvalidKey
	}
	pk := &PublicKey{params: params, ok: true}
	copy(pk.raw[:pkB], encoding)
	copy(pk.seedA[:], encoding[:lenSeedA])
	unpackMatrix(params, pk.b[:n*nBar], encoding[lenSeedA:pkB])
	frodoShake(params, pk.pkh[:lenPKH], pk.raw[:pkB])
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
//
// nopanic:allow-stdlib-encapsulator
func (pk *PublicKey) Encapsulate() (sharedKey, ciphertext []byte) {
	if pk == nil || !pk.ok {
		panic("pqc: uninitialized public key")
	}
	ss := make([]byte, pk.params.lenSS)
	ct := make([]byte, pk.params.ctBytes)
	if err := pk.EncapsulateTo(ss, ct); err != nil {
		panic(err)
	}
	return ss, ct
}

// EncapsulateTo writes the shared secret and salted ciphertext into exact-length buffers.
func (pk *PublicKey) EncapsulateTo(sharedKey, ciphertext []byte) error {
	if pk == nil || !pk.ok {
		return pqc.ErrInvalidKey
	}
	lenMu, lenSalt := pk.params.lenMu, pk.params.lenSalt
	if len(sharedKey) != pk.params.lenSS || len(ciphertext) != pk.params.ctBytes || lenMu <= 0 || lenMu > maxMu || lenSalt <= 0 || lenSalt > maxSalt {
		return pqc.ErrShortBuffer
	}
	if slicealias.AnyOverlap(sharedKey, ciphertext) {
		return pqc.ErrInvalidInput
	}
	var mu [maxMu]byte
	var salt [maxSalt]byte
	_, _ = rand.Read(mu[:lenMu])
	_, _ = rand.Read(salt[:lenSalt])
	pk.encapsCore(sharedKey, ciphertext, mu[:lenMu], salt[:lenSalt])
	subtleext.ClearBytes(mu[:])
	subtleext.ClearBytes(salt[:])
	return nil
}

type encapSlices struct {
	ctSlice  []byte
	ssSlice  []byte
	mu       []byte
	salt     []byte
	seKSlice []byte
}

func (pk *PublicKey) encapsCore(sharedKey, ciphertext, mu, salt []byte) {
	p := pk.params
	ctB, lenSE, lenSS, lenPKH := p.ctBytes, p.lenSeedSE, p.lenSS, p.lenPKH
	if ctB <= 0 || ctB > maxCTBytes || lenSE <= 0 || lenSE > maxSeedSE || lenSS <= 0 || lenSS > 32 || lenPKH <= 0 || lenPKH > 32 {
		return
	}
	var ssBuf [32]byte
	var ctBuf [maxCTBytes]byte
	var seedSEAndK [maxSeedSE + 32]byte
	ctSlice, ssSlice := ctBuf[:ctB], ssBuf[:lenSS]
	seKSlice := seedSEAndK[:lenSE+lenSS]
	pkhSlice := pk.pkh[:lenPKH]
	secretmem.Do(func() {
		frodoShake(p, seKSlice, pkhSlice, mu, salt)
		pk.encapsPackAndDerive(encapSlices{ctSlice: ctSlice, ssSlice: ssSlice, mu: mu, salt: salt, seKSlice: seKSlice})
		subtleext.ClearBytes(seKSlice)
	})
	copy(ciphertext, ctSlice)
	copy(sharedKey, ssSlice)
	subtleext.Clear32(&ssBuf)
	subtleext.ClearBytes(ctSlice)
}

func takeBytes(s []byte, n int) (head, tail []byte, ok bool) {
	if n < 0 || len(s) < n {
		return nil, nil, false
	}
	return s[:n], s[n:], true
}

func (pk *PublicKey) encapsPackAndDerive(in encapSlices) {
	p := pk.params
	n, lenSE, c1B, c2B := p.n, p.lenSeedSE, p.c1Bytes, p.c2Bytes
	if n <= 0 || n > maxN {
		return
	}
	sePart, kPart, ok := takeBytes(in.seKSlice, lenSE)
	if !ok {
		return
	}
	c1Dst, ctRem, ok := takeBytes(in.ctSlice, c1B)
	if !ok {
		return
	}
	c2Dst, saltDst, ok := takeBytes(ctRem, c2B)
	if !ok {
		return
	}
	var bp [nBar][maxN]uint16
	var cMat [nBar * nBar]uint16
	pk.pkeEncrypt(&bp, &cMat, in.mu, sePart)
	var bpFlat [nBar * maxN]uint16
	flattenNBarRows(&bpFlat, &bp, n)
	if nBar*n <= len(bpFlat) {
		packMatrix(p, c1Dst, bpFlat[:nBar*n])
	}
	packMatrix(p, c2Dst, cMat[:])
	copy(saltDst, in.salt)
	frodoShake(p, in.ssSlice, in.ctSlice, kPart)
	clear(bp[:])
	clear(bpFlat[:])
	clear(cMat[:])
}

func flattenNBarRows(dst *[nBar * maxN]uint16, src *[nBar][maxN]uint16, n int) {
	if n <= 0 || n > maxN {
		return
	}
	flatRem := dst[:nBar*n]
	for m := range nBar {
		if len(flatRem) < n {
			break
		}
		copy(flatRem[:n], src[m][:n])
		flatRem = flatRem[n:]
	}
}

func unflattenNBarRows(dst *[nBar][maxN]uint16, src *[nBar * maxN]uint16, n int) {
	if n <= 0 || n > maxN {
		return
	}
	flatRem := src[:nBar*n]
	for m := range nBar {
		if len(flatRem) < n {
			break
		}
		copy(dst[m][:n], flatRem[:n])
		flatRem = flatRem[n:]
	}
}

func sampleNBarRows(p Parameters, dst *[nBar][maxN]uint16, rem []byte) []byte {
	n := p.n
	if n <= 0 || n > maxN {
		return rem
	}
	rowBytes := 2 * n
	for m := range nBar {
		if len(rem) < rowBytes {
			break
		}
		sampleNoise(p, dst[m][:n], rem[:rowBytes])
		rem = rem[rowBytes:]
	}
	return rem
}

func (pk *PublicKey) pkeEncrypt(bp *[nBar][maxN]uint16, cMat *[nBar * nBar]uint16, mu, seedSE []byte) {
	p := pk.params
	n := p.n
	totalBytes := 2 * (2*nBar*n + nBar*nBar)
	var noiseRaw [2 * (2*nBar*maxN + nBar*nBar)]byte
	if n <= 0 || n > maxN || totalBytes <= 0 || totalBytes > len(noiseRaw) {
		return
	}
	dom := [1]byte{0x96}
	frodoShake(p, noiseRaw[:totalBytes], dom[:], seedSE)

	var sp, ep [nBar][maxN]uint16
	var epp [nBar * nBar]uint16
	rem := sampleNBarRows(p, &sp, noiseRaw[:totalBytes])
	rem = sampleNBarRows(p, &ep, rem)
	if len(rem) >= 2*nBar*nBar {
		sampleNoise(p, epp[:], rem[:2*nBar*nBar])
	}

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
}

// PrivateKey is an ISO FrodoKEM decapsulation key implementing crypto.Decapsulator.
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
	if !params.valid() {
		return nil, pqc.ErrInvalidInput
	}
	seedB := params.seedBytes
	if seedB <= 0 || seedB > 112 {
		return nil, pqc.ErrInvalidInput
	}
	var seed [112]byte
	_, _ = rand.Read(seed[:seedB])
	sk, err := NewPrivateKey(params, seed[:seedB])
	subtleext.ClearBytes(seed[:])
	return sk, err
}

func splitSeedParts(p Parameters, seed []byte) (sPart, seedSE, zPart []byte, ok bool) {
	lenS, lenSE := p.lenS, p.lenSeedSE
	if len(seed) != p.seedBytes || lenS <= 0 || lenSE <= 0 || len(seed) < lenS {
		return nil, nil, nil, false
	}
	sPart = seed[:lenS]
	rem := seed[lenS:]
	if len(rem) < lenSE {
		return nil, nil, nil, false
	}
	return sPart, rem[:lenSE], rem[lenSE:], true
}

func sampleKeyGenNoise(p Parameters, sT *[nBar][maxN]uint16, eMat *[maxN * nBar]uint16, seedSE []byte) bool {
	n := p.n
	totalBytes := 2 * 2 * nBar * n
	var noiseRaw [2 * 2 * nBar * maxN]byte
	if n <= 0 || n > maxN || totalBytes <= 0 || totalBytes > len(noiseRaw) {
		return false
	}
	dom := [1]byte{0x5F}
	frodoShake(p, noiseRaw[:totalBytes], dom[:], seedSE)
	rem := sampleNBarRows(p, sT, noiseRaw[:totalBytes])
	if len(rem) >= n*nBar*2 {
		sampleNoise(p, eMat[:n*nBar], rem[:n*nBar*2])
	}
	subtleext.ClearBytes(noiseRaw[:totalBytes])
	return true
}

func buildPublicFromNoise(params Parameters, seedA [lenSeedA]byte, sT *[nBar][maxN]uint16, eMat *[maxN * nBar]uint16) *PublicKey {
	n, pkB, lenPKH := params.n, params.pkBytes, params.lenPKH
	pub := &PublicKey{params: params, seedA: seedA, ok: true}
	if n <= 0 || n > maxN || pkB <= lenSeedA || pkB > maxPKBytes || lenPKH <= 0 || lenPKH > 32 {
		return pub
	}
	gen := newATileGen(params, &seedA)
	gen.mulAddASPlusE(&pub.b, sT, eMat)
	copy(pub.raw[:lenSeedA], seedA[:])
	packMatrix(params, pub.raw[lenSeedA:pkB], pub.b[:n*nBar])
	frodoShake(params, pub.pkh[:lenPKH], pub.raw[:pkB])
	return pub
}

// NewPrivateKey derives a FrodoKEM keypair deterministically from (s || seedSE || z).
func NewPrivateKey(params Parameters, seed []byte) (*PrivateKey, error) {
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
	var noiseOK bool
	secretmem.Do(func() {
		frodoShake(params, seedA[:], zPart)
		noiseOK = sampleKeyGenNoise(params, &sT, &eMat, seedSE)
		if noiseOK {
			pub = buildPublicFromNoise(params, seedA, &sT, &eMat)
			packSecretKey(params, raw[:], secretKeyParts{s: sPart, pkRaw: pub.raw[:], sT: &sT, pkh: pub.pkh[:]})
		}
		clear(eMat[:])
	})
	if !noiseOK || pub == nil {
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

func packSecretKey(p Parameters, dst []byte, parts secretKeyParts) {
	n, lenS, pkB, lenPKH := p.n, p.lenS, p.pkBytes, p.lenPKH
	if n <= 0 || n > maxN || lenS <= 0 || pkB <= 0 || lenPKH <= 0 || len(dst) < lenS {
		return
	}
	copy(dst[:lenS], parts.s)
	dst = dst[lenS:]
	if len(dst) < pkB {
		return
	}
	copy(dst[:pkB], parts.pkRaw)
	dst = packSTMatrix(dst[pkB:], parts.sT, n)
	if len(dst) >= lenPKH {
		copy(dst[:lenPKH], parts.pkh)
	}
}

func packSTMatrix(dst []byte, sT *[nBar][maxN]uint16, n int) []byte {
	if n <= 0 || n > maxN {
		return dst
	}
	for m := range nBar {
		for j := range n {
			if len(dst) < 2 {
				return dst
			}
			binary.LittleEndian.PutUint16(dst[:2], sT[m][j])
			dst = dst[2:]
		}
	}
	return dst
}

func unpackSTMatrix(dst *[nBar][maxN]uint16, src []byte, n int) ([]byte, bool) {
	if n <= 0 || n > maxN {
		return nil, false
	}
	rem := src
	for m := range nBar {
		for j := range n {
			if len(rem) < 2 {
				return nil, false
			}
			dst[m][j] = binary.LittleEndian.Uint16(rem[:2])
			rem = rem[2:]
		}
	}
	return rem, true
}

func splitSKHeader(params Parameters, encoding []byte) (sPart, pkEnc, rest []byte, ok bool) {
	lenS, pkB := params.lenS, params.pkBytes
	if len(encoding) != params.skBytes || params.skBytes > maxSKBytes || lenS <= 0 || lenS > 32 || pkB <= 0 || params.lenPKH <= 0 || params.lenPKH > 32 {
		return nil, nil, nil, false
	}
	var rem []byte
	sPart, rem, ok = takeBytes(encoding, lenS)
	if !ok {
		return nil, nil, nil, false
	}
	pkEnc, rest, ok = takeBytes(rem, pkB)
	return sPart, pkEnc, rest, ok
}

// NewPrivateKeyFromExpanded parses an ISO expanded FrodoKEM private key (s || pk || S^T || pkh).
func NewPrivateKeyFromExpanded(params Parameters, encoding []byte) (*PrivateKey, error) {
	if !params.valid() {
		return nil, pqc.ErrInvalidInput
	}
	sPart, pkEnc, rest, ok := splitSKHeader(params, encoding)
	if !ok {
		return nil, pqc.ErrInvalidKey
	}
	pub, err := NewPublicKey(params, pkEnc)
	if err != nil {
		return nil, pqc.ErrInvalidKey
	}
	var sT [nBar][maxN]uint16
	defer clear(sT[:])
	rem, ok := unpackSTMatrix(&sT, rest, params.n)
	lenPKH := params.lenPKH
	if !ok || lenPKH <= 0 || lenPKH > 32 || len(rem) < lenPKH || subtleext.EqualBytes(rem[:lenPKH], pub.pkh[:lenPKH]) != 1 {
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

// Encapsulator implements crypto.Decapsulator.
func (sk *PrivateKey) Encapsulator() crypto.Encapsulator {
	if sk == nil || sk.pub == nil {
		return nil
	}
	return sk.pub
}

// Seed returns a fresh copy of the key generation seed (s || seedSE || z), or pqc.ErrNoSeed if loaded from expanded bytes.
func (sk *PrivateKey) Seed() ([]byte, error) {
	if sk == nil {
		return nil, pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	seedB := sk.params.seedBytes
	if sk.destroyed {
		sk.mu.RUnlock()
		return nil, pqc.ErrKeyDestroyed
	}
	if sk.pub == nil || !sk.params.valid() || seedB <= 0 || seedB > len(sk.seed) {
		sk.mu.RUnlock()
		return nil, pqc.ErrInvalidKey
	}
	if !sk.hasSeed {
		sk.mu.RUnlock()
		return nil, pqc.ErrNoSeed
	}
	out := make([]byte, seedB)
	copy(out, sk.seed[:seedB])
	sk.mu.RUnlock()
	return out, nil
}

// SeedTo writes the key generation seed (s || seedSE || z) into dst without allocating.
func (sk *PrivateKey) SeedTo(dst []byte) error {
	if sk == nil {
		return pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed {
		return pqc.ErrKeyDestroyed
	}
	seedB := sk.params.seedBytes
	if sk.pub == nil || !sk.params.valid() || seedB <= 0 || seedB > len(sk.seed) {
		return pqc.ErrInvalidKey
	}
	if !sk.hasSeed {
		return pqc.ErrNoSeed
	}
	if len(dst) != seedB {
		return pqc.ErrShortBuffer
	}
	copy(dst, sk.seed[:seedB])
	return nil
}

// ExpandedBytes returns a fresh copy of the expanded ISO FrodoKEM private key.
func (sk *PrivateKey) ExpandedBytes() ([]byte, error) {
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

// Decapsulate implements crypto.Decapsulator.
func (sk *PrivateKey) Decapsulate(ciphertext []byte) ([]byte, error) {
	if sk == nil {
		return nil, pqc.ErrInvalidKey
	}
	ss := make([]byte, sk.params.lenSS)
	if err := sk.DecapsulateTo(ss, ciphertext); err != nil {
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
	if len(ciphertext) != sk.params.ctBytes {
		return pqc.ErrInvalidCiphertext
	}
	if len(sharedKey) != sk.params.lenSS {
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
	var ctLocal [maxCTBytes]byte
	copy(ctLocal[:ctB], ciphertext)
	ctIn := ctLocal[:ctB]
	sTLocal := sk.sT
	sLocal := sk.s

	var ssBuf [32]byte
	ssSlice := ssBuf[:lenSS]
	secretmem.Do(func() {
		sk.decapsCore(ssSlice, ctIn, &sTLocal, &sLocal)
	})
	copy(sharedKey, ssSlice)
	clear(sTLocal[:])
	subtleext.Clear32(&sLocal)
	subtleext.Clear32(&ssBuf)
	subtleext.ClearBytes(ctLocal[:])
	return nil
}

func unpackCTParts(p Parameters, bp *[nBar][maxN]uint16, cMat *[nBar * nBar]uint16, ct []byte) (salt []byte, ok bool) {
	c1B, c2B, n := p.c1Bytes, p.c2Bytes, p.n
	if n <= 0 || n > maxN || c1B <= 0 || c2B <= 0 || len(ct) < c1B {
		return nil, false
	}
	ctC1 := ct[:c1B]
	rem := ct[c1B:]
	if len(rem) < c2B {
		return nil, false
	}
	var bpFlat [nBar * maxN]uint16
	unpackMatrix(p, bpFlat[:nBar*n], ctC1)
	unflattenNBarRows(bp, &bpFlat, n)
	unpackMatrix(p, cMat[:], rem[:c2B])
	clear(bpFlat[:])
	return rem[c2B:], true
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

func (sk *PrivateKey) decapsFinalize(in frodoDecapFinalizeIn) {
	p := sk.params
	lenSE, lenSS, lenPKH := p.lenSeedSE, p.lenSS, p.lenPKH
	if lenSE <= 0 || lenSE > maxSeedSE || lenSS <= 0 || lenSS > 32 || lenPKH <= 0 || lenPKH > 32 || len(in.ssOut) < lenSS {
		return
	}
	ssOut := in.ssOut[:lenSS]
	var seedSEAndK [maxSeedSE + 32]byte
	seKSlice := seedSEAndK[:lenSE+lenSS]
	frodoShake(p, seKSlice, sk.pub.pkh[:lenPKH], in.muPrime, in.salt)
	sePart, kPart, ok := takeBytes(seKSlice, lenSE)
	if !ok {
		return
	}

	var bpCheck [nBar][maxN]uint16
	var cCheck [nBar * nBar]uint16
	sk.pub.pkeEncrypt(&bpCheck, &cCheck, in.muPrime, sePart)

	eq := ctEqualMatrices(ctMatPair{in.bp, &bpCheck, in.cMat, &cCheck}, p.n)
	kBar := *in.sKey
	subtleext.CopySlice(eq, kBar[:lenSS], kPart)
	frodoShake(p, ssOut, in.ct, kBar[:lenSS])

	clear(bpCheck[:])
	clear(cCheck[:])
	subtleext.ClearBytes(seedSEAndK[:])
	subtleext.Clear32(&kBar)
}

func (sk *PrivateKey) decapsCore(ssOut, ct []byte, sT *[nBar][maxN]uint16, sKey *[32]byte) {
	p := sk.params
	lenMu := p.lenMu
	if lenMu <= 0 || lenMu > maxMu {
		return
	}
	var bp [nBar][maxN]uint16
	var cMat [nBar * nBar]uint16
	salt, ok := unpackCTParts(p, &bp, &cMat, ct)
	if !ok {
		return
	}
	var wMat, mMat [nBar * nBar]uint16
	mulBS(p, &wMat, &bp, sT)
	for i := range nBar * nBar {
		mMat[i] = (cMat[i] - wMat[i]) & p.qMask
	}
	var muPrime [maxMu]byte
	decodeMu(p, muPrime[:lenMu], &mMat)

	sk.decapsFinalize(frodoDecapFinalizeIn{
		ssOut: ssOut, ct: ct, muPrime: muPrime[:lenMu], salt: salt, bp: &bp, cMat: &cMat, sKey: sKey,
	})
	clear(bp[:])
	clear(cMat[:])
	clear(wMat[:])
	clear(mMat[:])
	subtleext.ClearBytes(muPrime[:])
}

type ctMatPair struct {
	bp      *[nBar][maxN]uint16
	bpCheck *[nBar][maxN]uint16
	cMat    *[nBar * nBar]uint16
	cCheck  *[nBar * nBar]uint16
}

func ctEqualMatrices(m ctMatPair, n int) uint8 {
	if n <= 0 || n > maxN {
		return 0
	}
	eq := ctEqualU16(m.cMat[:], m.cCheck[:])
	for r := range nBar {
		eq &= ctEqualU16(m.bp[r][:n], m.bpCheck[r][:n])
	}
	return eq
}

// Destroy wipes private key material and marks sk unusable.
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
