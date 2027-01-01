// Package sdith implements an experimental clean-room v0 track of NIST Round 3
// Syndrome-Decoding-in-the-Head (SDitH) signatures over GF(256) using
// VOLE-in-the-Head QuickSilver polynomial checks.
//
// Secret-bearing keygen and signing compute paths use constant-time,
// hardware-division-free Barrett reduction, masked Fisher-Yates sampling,
// GF(256) VOLEitH witness evaluation, Layer 1 Gobra-verified parameter, layout,
// and bounds cores, and internal/secretmem.Do erasure wrappers.
package sdith

import (
	"crypto"
	"crypto/sha3"
	"crypto/subtle"
	"sync"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/policy"
	"gosuda.org/pqc/internal/secretmem"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/rng"
	"gosuda.org/pqc/sign/exp/internal/sigapi"
	"gosuda.org/pqc/sign/exp/internal/voleith"
)

const (
	domExpandSK = "gosuda.pqc.exp.sdith.v1.expand.sk"
	domExpandH  = "gosuda.pqc.exp.sdith.v1.expand.h"
	domMu       = "gosuda.pqc.exp.sdith.v1.mu"
	domRho      = "gosuda.pqc.exp.sdith.v1.rho"
)

// Parameters identifies an SDitH-GF(256) parameter set.
type Parameters struct {
	id     uint8
	name   string
	n      int   // total code length (split into blocks equal chunks of size bLen <= 240)
	k      int   // code dimension (m = n - k parity-check rows)
	blocks int   // number of regular-weight blocks
	bLen   int32 // precomputed n / blocks
	t      int   // exact Hamming weight per block (total weight w = blocks * t)
}

func SDitHL1GF256() Parameters {
	return Parameters{id: sdithID1, name: "SDitH-L1-GF256", n: 230, k: 126, blocks: 2, bLen: 115, t: 40}
}

func SDitHL3GF256() Parameters {
	return Parameters{id: sdithID3, name: "SDitH-L3-GF256", n: 352, k: 192, blocks: 2, bLen: 176, t: 60}
}

func SDitHL5GF256() Parameters {
	return Parameters{id: sdithID5, name: "SDitH-L5-GF256", n: 480, k: 256, blocks: 2, bLen: 240, t: 80}
}

func uniformDepths8(n int) []uint8 {
	out := make([]uint8, n)
	for i := range out {
		out[i] = 8
	}
	return out
}

func (p Parameters) voleCfg() voleith.Config {
	wBits := uint32((p.n + p.blocks*p.t) * 8) //nolint:gosec // bounded parameter dimensions
	switch p.id {
	case sdithID1:
		return voleith.Config{Field: voleith.Field128(), Depths: uniformDepths8(16), WitnessBits: wBits}
	case sdithID3:
		return voleith.Config{Field: voleith.Field192(), Depths: uniformDepths8(24), WitnessBits: wBits}
	case sdithID5:
		return voleith.Config{Field: voleith.Field256(), Depths: uniformDepths8(32), WitnessBits: wBits}
	default:
		return voleith.Config{}
	}
}

func (p Parameters) valid() bool { return validSDitHParamID(p.id) }
func (p Parameters) String() string {
	if !p.valid() {
		return "sdith-invalid"
	}
	return p.name
}
func (p Parameters) m() int        { return p.n - p.k }
func (p Parameters) blockLen() int { return int(p.bLen) }

func (p Parameters) layout() sdithLayout {
	spec, ok := sdithParamSpecForID(p.id)
	if !ok {
		return sdithLayout{}
	}
	lay, ok := sdithComputeLayout(spec)
	if !ok {
		return sdithLayout{}
	}
	return lay
}

// PublicKeySize returns seedH(16B) || syndrome(m bytes).
func (p Parameters) PublicKeySize() int { return int(p.layout().pkSize) }

// PrivateKeySize returns the 32-byte compact private seed length.
func (p Parameters) PrivateKeySize() int { return int(p.layout().skSize) }

// SignatureSize returns the VOLEitH QuickSilver proof byte length.
func (p Parameters) SignatureSize() int { return int(p.layout().sigSize) }

// expandParityMatrix expands the non-systematic right block H' (m x k) over GF(256).
// Full systematic parity check matrix is H = [I_m | H'].
func expandParityMatrix(p Parameters, seedH []byte) []byte {
	hMat := make([]byte, p.m()*p.k)
	xof := sha3.NewSHAKE256()
	_, _ = xof.Write([]byte(domExpandH))
	_, _ = xof.Write([]byte{p.id})
	_, _ = xof.Write(seedH)
	_, _ = xof.Read(hMat)
	return hMat
}

// sampleSecretVector derives seedH and a weight-(blocks*t) vector x in GF(256)^n
// with exact Hamming weight t in each block of size n/blocks, plus monic locator polynomials S_b(X).
func sampleSecretVector(p Parameters, seedSK []byte) (seedH, xVec, locCoeffs []byte, ok bool) {
	spec, okS := sdithParamSpecForID(p.id)
	if _, covOK := sdithVerifyBlockCoverage(spec); !okS || !covOK {
		return nil, nil, nil, false
	}
	xof := sha3.NewSHAKE256()
	defer xof.Reset()
	_, _ = xof.Write([]byte(domExpandSK))
	_, _ = xof.Write([]byte{p.id})
	_, _ = xof.Write(seedSK)

	seedH = make([]byte, seedHSize)
	_, _ = xof.Read(seedH)
	xVec = make([]byte, p.n)
	locCoeffs = make([]byte, p.blocks*p.t)
	randBuf := make([]byte, 4)
	defer subtleext.ClearBytes(randBuf)

	ctx := secretBlockCtx{spec: spec, xof: xof, randBuf: randBuf, bLen: p.bLen, xVec: xVec, locCoeffs: locCoeffs}
	for blk := range p.blocks {
		if !sampleSecretBlock(ctx, blk) {
			subtleext.ClearBytes(xVec)
			subtleext.ClearBytes(locCoeffs)
			return nil, nil, nil, false
		}
	}
	return seedH, xVec, locCoeffs, true
}

type secretBlockCtx struct {
	spec                     sdithParamSpec
	xof                      *sha3.SHAKE
	randBuf, xVec, locCoeffs []byte
	bLen                     int32
}

func shuffleSecretPerm(ctx secretBlockCtx, perm []byte) bool {
	if !sdithInitPermIdentity(perm, int(ctx.bLen)) {
		return false
	}
	// Constant-time Fisher-Yates shuffle to select t distinct positions in block.
	for i := range int(ctx.spec.t) {
		mod, modOK := sdithShuffleModulus(ctx.spec, i)
		if !modOK {
			return false
		}
		_, _ = ctx.xof.Read(ctx.randBuf[:2])
		raw := uint16(ctx.randBuf[0]) | uint16(ctx.randBuf[1])<<8
		j := i + barrettModU16(raw, mod)
		ctSwapPerm(perm, i, uint8(j)) //nolint:gosec // j < bLen <= 240
	}
	return true
}

func sampleSecretBlock(ctx secretBlockCtx, blk int) bool {
	spec := ctx.spec
	perm := make([]byte, ctx.bLen)
	defer subtleext.ClearBytes(perm)
	if !shuffleSecretPerm(ctx, perm) {
		return false
	}
	bLo, bHi, bOK := sdithBlockSliceBounds(spec, blk)
	lLo, lHi, lOK := sdithLocatorCoeffBounds(spec, blk)
	if !bOK || bHi > len(ctx.xVec) || !lOK || lHi > len(ctx.locCoeffs) {
		return false
	}
	blkSlice := ctx.xVec[bLo:bHi]
	roots := make([]byte, spec.t)
	defer subtleext.ClearBytes(roots)
	for i := range int(spec.t) {
		pos := perm[i]
		_, _ = ctx.xof.Read(ctx.randBuf[:1])
		val := ctx.randBuf[0]
		// pqc:declassify=sdith_nonzero_byte_rejection_independent
		for subtleext.DeclassifyBool(val == 0, "sdith-nonzero-byte-rejection") {
			_, _ = ctx.xof.Read(ctx.randBuf[:1])
			val = ctx.randBuf[0]
		}
		ctScatterByte(blkSlice, pos, val)
		roots[i] = pos + 1
	}
	poly := buildMonicLocator(roots)
	defer subtleext.ClearBytes(poly)
	if !sdithCheckMonicLocatorLen(spec, len(poly)) {
		return false
	}
	copy(ctx.locCoeffs[lLo:lHi], poly[:spec.t])
	return true
}

// buildMonicLocator returns coefficients [c_0, ..., c_{t-1}, 1] of prod_{r in roots} (X + r).
func buildMonicLocator(roots []byte) []byte {
	t := len(roots)
	poly := make([]byte, t+1)
	poly[0] = 1
	for i, r := range roots {
		// Multiply poly by (X + r) in GF(256)[X].
		for d := i + 1; d >= 1; d-- {
			poly[d] = poly[d-1] ^ voleith.GF256Mul(poly[d], r)
		}
		poly[0] = voleith.GF256Mul(poly[0], r)
	}
	return poly
}

func computeSyndrome(p Parameters, hMat, xVec []byte) ([]byte, bool) {
	spec, ok := sdithParamSpecForID(p.id)
	if !ok {
		return nil, false
	}
	m, k := p.m(), p.k
	if len(xVec) < p.n || len(hMat) < m*k {
		return nil, false
	}
	y := make([]byte, m)
	for r := range m {
		rLo, rHi, rOK := sdithSyndromeRowBounds(spec, r)
		if !rOK {
			return nil, false
		}
		sum := xVec[r]
		row := hMat[rLo:rHi]
		for c := range k {
			sum ^= voleith.GF256Mul(row[c], xVec[m+c])
		}
		y[r] = sum
	}
	return y, true
}

type sdithEvalCtx struct {
	spec    sdithParamSpec
	hMat, y []byte
}

// evalSDitHProver checks H*x == y (linear) and x_j * S_b(alpha_j) == 0 (degree-2) on prover.
func evalSDitHProver(p Parameters, hMat, y []byte, ps *voleith.ProverState) bool {
	spec, ok := sdithParamSpecForID(p.id)
	if !ok {
		return false
	}
	xAuth := make([]voleith.ValTag, p.n)
	defer voleith.ClearValTags(xAuth)
	for i := range p.n {
		vt, okW := ps.WitnessByteOK(i)
		if !okW {
			return false
		}
		xAuth[i] = vt
	}
	if !evalSDitHProverSyndrome(sdithEvalCtx{spec, hMat, y}, xAuth, ps) {
		return false
	}
	coeffs := make([]voleith.ValTag, spec.t)
	defer voleith.ClearValTags(coeffs)
	pb := sdithProverBlock{spec: spec, xAuth: xAuth, coeffs: coeffs, ps: ps}
	for blk := range int(spec.blocks) {
		if !pb.eval(blk) {
			return false
		}
	}
	return true
}

func evalSDitHProverSyndrome(ctx sdithEvalCtx, xAuth []voleith.ValTag, ps *voleith.ProverState) bool {
	f := ps.Field
	m, k := int(ctx.spec.n-ctx.spec.k), int(ctx.spec.k)
	if len(xAuth) < int(ctx.spec.n) || len(ctx.y) < m {
		return false
	}
	for r := range m {
		rLo, rHi, rOK := sdithSyndromeRowBounds(ctx.spec, r)
		if !rOK || rHi > len(ctx.hMat) {
			return false
		}
		sum := xAuth[r]
		row := ctx.hMat[rLo:rHi]
		for c := range k {
			coeff := f.EmbedByte(row[c])
			sum.Val = f.Add(sum.Val, f.Mul(coeff, xAuth[m+c].Val))
			sum.Tag = f.Add(sum.Tag, f.Mul(coeff, xAuth[m+c].Tag))
		}
		sum.Val = f.Add(sum.Val, f.EmbedByte(ctx.y[r]))
		ps.AddLinear(sum)
	}
	return true
}

type sdithProverBlock struct {
	spec          sdithParamSpec
	xAuth, coeffs []voleith.ValTag
	ps            *voleith.ProverState
}

func (b sdithProverBlock) eval(blk int) bool {
	bLo, bHi, bOK := sdithBlockSliceBounds(b.spec, blk)
	if !bOK || bHi > len(b.xAuth) {
		return false
	}
	for d := range int(b.spec.t) {
		wIdx, wOK := sdithWitnessLocatorIndex(b.spec, blk, d)
		if !wOK {
			return false
		}
		vt, okW := b.ps.WitnessByteOK(wIdx)
		if !okW {
			return false
		}
		b.coeffs[d] = vt
	}
	for pos := range int(b.spec.blockLen) {
		alpha, aOK := sdithEvalPoint(pos, int(b.spec.blockLen))
		if !aOK {
			return false
		}
		b.ps.AddQuad(b.xAuth[bLo+pos], evalLocatorProver(b.ps.Field, b.coeffs, alpha), voleith.ValTag{})
	}
	return true
}

func evalLocatorProver(f voleith.Field, coeffs []voleith.ValTag, alpha byte) voleith.ValTag {
	var sum voleith.ValTag
	pow := byte(1)
	for _, c := range coeffs {
		pEmb := f.EmbedByte(pow)
		sum.Val = f.Add(sum.Val, f.Mul(pEmb, c.Val))
		sum.Tag = f.Add(sum.Tag, f.Mul(pEmb, c.Tag))
		pow = voleith.GF256Mul(pow, alpha)
	}
	// Monic leading term 1 * alpha^t.
	sum.Val = f.Add(sum.Val, f.EmbedByte(pow))
	return sum
}

// evalSDitHVerifier runs the matching QuickSilver syndrome + locator checks on verifier.
func evalSDitHVerifier(p Parameters, hMat, y []byte, vs *voleith.VerifierState) bool {
	spec, ok := sdithParamSpecForID(p.id)
	if !ok {
		return false
	}
	xQ := make([]voleith.Elem, p.n)
	for i := range p.n {
		q, okW := vs.WitnessByteOK(i)
		if !okW {
			return false
		}
		xQ[i] = q
	}
	if !evalSDitHVerifierSyndrome(sdithEvalCtx{spec, hMat, y}, xQ, vs) {
		return false
	}
	vb := sdithVerifierBlock{spec: spec, xQ: xQ, coeffsQ: make([]voleith.Elem, spec.t), vs: vs}
	for blk := range int(spec.blocks) {
		if !vb.eval(blk) {
			return false
		}
	}
	return true
}

func evalSDitHVerifierSyndrome(ctx sdithEvalCtx, xQ []voleith.Elem, vs *voleith.VerifierState) bool {
	f := vs.Field
	m, k := int(ctx.spec.n-ctx.spec.k), int(ctx.spec.k)
	if len(xQ) < int(ctx.spec.n) || len(ctx.y) < m {
		return false
	}
	for r := range m {
		rLo, rHi, rOK := sdithSyndromeRowBounds(ctx.spec, r)
		if !rOK || rHi > len(ctx.hMat) {
			return false
		}
		sum := xQ[r]
		row := ctx.hMat[rLo:rHi]
		for c := range k {
			sum = f.Add(sum, f.Mul(f.EmbedByte(row[c]), xQ[m+c]))
		}
		sum = f.Add(sum, f.Mul(f.EmbedByte(ctx.y[r]), vs.Delta))
		vs.AddLinear(sum)
	}
	return true
}

type sdithVerifierBlock struct {
	spec        sdithParamSpec
	xQ, coeffsQ []voleith.Elem
	vs          *voleith.VerifierState
}

func (b sdithVerifierBlock) eval(blk int) bool {
	bLo, bHi, bOK := sdithBlockSliceBounds(b.spec, blk)
	if !bOK || bHi > len(b.xQ) {
		return false
	}
	for d := range int(b.spec.t) {
		wIdx, wOK := sdithWitnessLocatorIndex(b.spec, blk, d)
		if !wOK {
			return false
		}
		q, okW := b.vs.WitnessByteOK(wIdx)
		if !okW {
			return false
		}
		b.coeffsQ[d] = q
	}
	for pos := range int(b.spec.blockLen) {
		alpha, aOK := sdithEvalPoint(pos, int(b.spec.blockLen))
		if !aOK {
			return false
		}
		b.vs.AddQuad(b.xQ[bLo+pos], evalLocatorVerifier(b.vs.Field, b.coeffsQ, alpha, b.vs.Delta), voleith.Elem{})
	}
	return true
}

func evalLocatorVerifier(f voleith.Field, coeffsQ []voleith.Elem, alpha byte, delta voleith.Elem) voleith.Elem {
	var acc voleith.Elem
	pow := byte(1)
	for _, c := range coeffsQ {
		acc = f.Add(acc, f.Mul(f.EmbedByte(pow), c))
		pow = voleith.GF256Mul(pow, alpha)
	}
	return f.Add(acc, f.Mul(f.EmbedByte(pow), delta))
}

func hashMu(p Parameters, pkRaw []byte, ctxStr string, msg []byte) []byte {
	out := make([]byte, 2*p.voleCfg().Field.BytesLen())
	xof := sha3.NewSHAKE256()
	_, _ = xof.Write([]byte(domMu))
	_, _ = xof.Write([]byte{p.id, byte(len(ctxStr))}) //nolint:gosec // context validated <= 255
	_, _ = xof.Write([]byte(ctxStr))
	_, _ = xof.Write(pkRaw)
	_, _ = xof.Write(msg)
	_, _ = xof.Read(out)
	return out
}

// Support reports which key creation operations use the local implementation.
// It does not evaluate caller-supplied entropy or report FIPS approval.
func (p Parameters) Support(op pqc.Operation) pqc.OperationSupport {
	if !p.valid() {
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
	switch op {
	case pqc.OpGenerateKey, pqc.OpImportPublicKey, pqc.OpImportSeed:
		return policy.Allow(pqc.BackendLocal)
	default:
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
}

// PublicKey is an immutable SDitH-GF(256) public key (seedH || syndrome y).
type PublicKey struct {
	params    Parameters
	raw, hMat []byte
}

// ImportPublicKey parses a raw SDitH public key for p and copies its encoding.
func (p Parameters) ImportPublicKey(encoded []byte) (*PublicKey, error) {
	if !p.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	if len(encoded) != p.PublicKeySize() {
		return nil, pqc.ErrInvalidKey
	}
	cp := append([]byte(nil), encoded...)
	return &PublicKey{params: p, raw: cp, hMat: expandParityMatrix(p, cp[:seedHSize])}, nil
}

// Parameters returns the public key parameter set.
func (pk *PublicKey) Parameters() Parameters {
	if pk == nil {
		return Parameters{}
	}
	return pk.params
}

// ExportRaw returns a caller-owned copy of the raw public key.
func (pk *PublicKey) ExportRaw() ([]byte, error) {
	if pk == nil || len(pk.raw) == 0 {
		return nil, pqc.ErrInvalidKey
	}
	return append([]byte(nil), pk.raw...), nil
}

// Support reports whether pk can export or verify using the local implementation.
func (pk *PublicKey) Support(op pqc.Operation) pqc.OperationSupport {
	if pk == nil || len(pk.raw) == 0 {
		return policy.Deny(pqc.ErrInvalidKey)
	}
	switch op {
	case pqc.OpExportRaw, pqc.OpVerify:
		return policy.Allow(pqc.BackendLocal)
	default:
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
}

// Equal reports whether x is the same public key.
func (pk *PublicKey) Equal(x crypto.PublicKey) bool {
	other, ok := x.(*PublicKey)
	if !ok || pk == nil || other == nil || !pk.params.valid() || pk.params != other.params || len(pk.raw) == 0 || len(other.raw) == 0 {
		return false
	}
	return subtle.ConstantTimeCompare(pk.raw, other.raw) == 1
}

// PrivateKey is a SDitH signing key. Use AsSigner to borrow it as a standard signer.
type PrivateKey struct {
	mu sync.RWMutex
	// +checklocks:mu
	destroyed bool
	params    Parameters
	pub       *PublicKey // zeroize:public
	// +checklocks:mu
	seed [seedSKSize]byte
	// +checklocks:mu
	witness []byte // x (n bytes) || locCoeffs (blocks*t bytes)
}

// GenerateKey generates a SDitH keypair with crypto/rand.
func GenerateKey(p Parameters) (*PrivateKey, error) {
	return generateKey(p, nil)
}

// GenerateKeyWithRNG generates a SDitH keypair with the required provider.
func GenerateKeyWithRNG(p Parameters, provider rng.Provider) (*PrivateKey, error) {
	if provider == nil {
		return nil, pqc.ErrInvalidInput
	}
	return generateKey(p, provider)
}

func generateKey(p Parameters, provider rng.Provider) (*PrivateKey, error) {
	if !p.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	var raw [seedSKSize]byte
	defer subtleext.ClearBytes(raw[:])
	if err := sigapi.Fill(provider, raw[:]); err != nil {
		return nil, err
	}
	return p.ImportSeed(raw[:])
}

// ImportSeed constructs a SDitH key from a seed for p.
func (p Parameters) ImportSeed(seed []byte) (*PrivateKey, error) {
	spec, ok := sdithParamSpecForID(p.id)
	if !ok {
		return nil, pqc.ErrUnsupportedSuite
	}
	if !sdithValidateKeySigLens(spec, p.PublicKeySize(), len(seed), p.SignatureSize()) {
		return nil, pqc.ErrInvalidKey
	}
	var pkRaw, hMat, witness []byte
	var keyOK bool
	secretmem.Do(func() {
		seedH, xVec, locCoeffs, okS := sampleSecretVector(p, seed)
		if !okS {
			return
		}
		defer subtleext.ClearBytes(xVec)
		defer subtleext.ClearBytes(locCoeffs)
		hMat = expandParityMatrix(p, seedH)
		y, okY := computeSyndrome(p, hMat, xVec)
		if !okY {
			return
		}
		pkRaw = append(append(make([]byte, 0, p.PublicKeySize()), seedH...), y...)
		witness = append(append(make([]byte, 0, len(xVec)+len(locCoeffs)), xVec...), locCoeffs...)
		keyOK = true
	})
	if _, _, _, splitOK := sdithWitnessSplitBounds(spec, len(witness)); !keyOK || !splitOK {
		subtleext.ClearBytes(witness)
		return nil, pqc.ErrInvalidKey
	}
	sk := &PrivateKey{params: p, pub: &PublicKey{params: p, raw: pkRaw, hMat: hMat}, witness: witness}
	copy(sk.seed[:], seed)
	return sk, nil
}

// Parameters returns the private key parameter set.
func (sk *PrivateKey) Parameters() Parameters {
	if sk == nil {
		return Parameters{}
	}
	return sk.params
}

// PublicKey returns the immutable verification key, even after Destroy.
func (sk *PrivateKey) PublicKey() *PublicKey {
	if sk == nil {
		return nil
	}
	return sk.pub
}

// Public returns the verification key as a crypto.PublicKey.
func (sk *PrivateKey) Public() crypto.PublicKey {
	if sk == nil || sk.pub == nil {
		return nil
	}
	return sk.pub
}

// ExportSeed returns a caller-owned copy of the SDitH seed.
func (sk *PrivateKey) ExportSeed() ([]byte, error) {
	out := make([]byte, seedSKSize)
	if err := sk.copySeed(out); err != nil {
		return nil, err
	}
	return out, nil
}

// Destroy erases the private key and prevents further signing or seed export.
func (sk *PrivateKey) Destroy() {
	if sk == nil {
		return
	}
	sk.mu.Lock()
	defer sk.mu.Unlock()
	if sk.destroyed || sk.pub == nil {
		return
	}
	pqc.ClearBytes(sk.seed[:])
	pqc.ClearBytes(sk.witness)
	sk.witness = nil
	sk.destroyed = true
}

func (sk *PrivateKey) sameParams(other *PrivateKey) bool {
	return sk != nil && other != nil && sk.params.valid() && sk.params == other.params
}

// Equal reports whether x is a live key with the same parameters and seed.
func (sk *PrivateKey) Equal(x crypto.PrivateKey) bool {
	other, ok := x.(*PrivateKey)
	if !ok || !sk.sameParams(other) {
		return false
	}
	if sk == other {
		sk.mu.RLock()
		alive := !sk.destroyed && sk.pub != nil
		sk.mu.RUnlock()
		return alive
	}
	var a, b [seedSKSize]byte
	defer subtleext.ClearBytes(a[:])
	defer subtleext.ClearBytes(b[:])
	return sk.copySeed(a[:]) == nil && other.copySeed(b[:]) == nil && subtle.ConstantTimeCompare(a[:], b[:]) == 1
}

func (sk *PrivateKey) copySeed(dst []byte) error {
	if sk == nil || sk.pub == nil {
		return pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if err := sk.checkLiveLocked(); err != nil {
		return err
	}
	copy(dst, sk.seed[:])
	return nil
}

func (sk *PrivateKey) signCore(msg []byte, ctxStr string, extraInput *[32]byte) ([]byte, error) {
	if sk == nil || sk.pub == nil {
		return nil, pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if err := sk.checkLiveLocked(); err != nil {
		return nil, err
	}
	var extra [32]byte
	if extraInput != nil {
		extra = *extraInput
	}
	defer subtleext.ClearBytes(extra[:])
	p := sk.params
	seedCopy := sk.seed
	defer subtleext.ClearBytes(seedCopy[:])
	witness, hMat, y := sk.witness, sk.pub.hMat, sk.pub.raw[seedHSize:]
	pubRaw := sk.pub.raw
	vc := p.voleCfg()
	var proof []byte
	var signOK bool
	secretmem.Do(func() {
		mu := hashMu(p, pubRaw, ctxStr, msg)
		rho := deriveSDitHRho(p.id, seedCopy[:], mu, extra[:])
		defer subtleext.ClearBytes(rho)
		in := voleith.ProveInput{Mu: mu, Rho: rho, Witness: witness}
		evalOK := false
		proof = voleith.Prove(vc, in, func(ps *voleith.ProverState) {
			evalOK = evalSDitHProver(p, hMat, y, ps)
			if !evalOK {
				ps.MarkFailed()
			}
		})
		signOK = evalOK && len(proof) == p.SignatureSize()
		subtleext.ClearBytes(seedCopy[:])
		subtleext.ClearBytes(extra[:])
	})
	if !signOK {
		return nil, pqc.ErrInvalidSignature
	}
	return proof, nil
}

func deriveSDitHRho(paramID uint8, seed, mu, extra []byte) []byte {
	rho := make([]byte, 32)
	xof := sha3.NewSHAKE256()
	_, _ = xof.Write([]byte(domRho))
	_, _ = xof.Write([]byte{paramID})
	_, _ = xof.Write(seed)
	_, _ = xof.Write(mu)
	_, _ = xof.Write(extra)
	_, _ = xof.Read(rho)
	return rho
}

// Verify checks an SDitH VOLEitH signature against msg with an empty context.
func (pk *PublicKey) Verify(msg, sig []byte) error {
	return pk.VerifyContext(msg, sig, "")
}

// VerifyContext verifies sig against msg and the exact context used when signing.
func (pk *PublicKey) VerifyContext(msg, sig []byte, ctxStr string) error {
	if pk == nil || !pk.params.valid() || len(pk.raw) == 0 {
		return pqc.ErrInvalidKey
	}
	if !validSDitHContextLen(len(ctxStr)) {
		return pqc.ErrContextTooLong
	}
	p := pk.params
	spec, ok := sdithParamSpecForID(p.id)
	if !ok || !sdithValidateKeySigLens(spec, len(pk.raw), seedSKSize, len(sig)) {
		return pqc.ErrInvalidSignature
	}
	mu := hashMu(p, pk.raw, ctxStr, msg)
	y := pk.raw[seedHSize:]
	evalOK := false
	verified := voleith.Verify(p.voleCfg(), mu, sig, func(vs *voleith.VerifierState) {
		evalOK = evalSDitHVerifier(p, pk.hMat, y, vs)
		if !evalOK {
			vs.MarkFailed()
		}
	})
	if !verified || !evalOK {
		return pqc.ErrInvalidSignature
	}
	return nil
}
