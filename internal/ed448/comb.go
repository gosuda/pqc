package ed448

import (
	"math/bits"

	"gosuda.org/pqc/internal/kernels"
)

// Non-extended MLSB-set signed comb parameters for T = 446-bit scalars on the
// 4-isogenous twisted Edwards curve -x^2 + y^2 = 1 - 39082*x^2*y^2 (a = -1, d' = -39082).
// Since W*V = 16 does not divide T = 446, L_pad = W*V*E = 448 > 446 and the top-bit
// sign d[111] = +1 unconditionally eliminates any carry out of bit 447.
const (
	combV         = 4
	combW         = 4
	combE         = 28
	combD         = combE * combV // 112
	combTableSize = 1 << (combW - 1)

	mask28 uint64 = (1 << 28) - 1
	mask47 uint64 = (1 << 47) - 1
	mask48 uint64 = (1 << 48) - 1
)

// preTwistPointAffine stores an affine point (x, y) on the twisted Edwards curve
// -x^2 + y^2 = 1 - 39082*x^2*y^2 in Niels-like form (y+x, y-x, 2*d'*x*y) with Z = 1.
type preTwistPointAffine struct {
	yPlusX  fieldElem
	yMinusX fieldElem
	d2T     fieldElem
}

// twistPoint represents a point on -x^2 + y^2 = 1 - 39082*x^2*y^2 in split extended
// coordinates (X : Y : Z : Ta : Tb) satisfying X*Y = Z*Ta*Tb.
type twistPoint struct {
	x  fieldElem
	y  fieldElem
	z  fieldElem
	ta fieldElem
	tb fieldElem
}

//ct:strict
//go:noinline
func twistPointIdentity(p *twistPoint) {
	feZero(&p.x)
	feOne(&p.y)
	feOne(&p.z)
	feZero(&p.ta)
	feOne(&p.tb)
}

//ct:strict
//go:noinline
func clearTwistPoint(p *twistPoint) {
	for i := range 8 { // ct:public-loop
		p.x[i] = 0
		p.y[i] = 0
		p.z[i] = 0
		p.ta[i] = 0
		p.tb[i] = 0
	}
}

//ct:strict
//go:noinline
func clearPreTwistPoint(p *preTwistPointAffine) {
	for i := range 8 { // ct:public-loop
		p.yPlusX[i] = 0
		p.yMinusX[i] = 0
		p.d2T[i] = 0
	}
}

//ct:strict
//go:noinline
func clearU112(p *u112) {
	p.lo = 0
	p.hi = 0
}

//ct:strict
//go:noinline
func clearU112x4(a, b, c, d *u112) {
	a.lo, a.hi = 0, 0
	b.lo, b.hi = 0, 0
	c.lo, c.hi = 0, 0
	d.lo, d.hi = 0, 0
}

//ct:strict
//go:noinline
func clearU32x4(p *[combV]uint32) {
	p[0], p[1], p[2], p[3] = 0, 0, 0, 0
}

//ct:strict
//go:noinline
func clearBytes56(p *[56]byte) {
	for i := range 7 { // ct:public-loop
		off := i * 8
		p[off+0] = 0
		p[off+1] = 0
		p[off+2] = 0
		p[off+3] = 0
		p[off+4] = 0
		p[off+5] = 0
		p[off+6] = 0
		p[off+7] = 0
	}
}

// twistDouble computes dst = 2*p on a = -1 twisted Edwards in split extended
// coordinates (3M + 4S). Safe when dst == p.
//
//ct:strict
//go:noinline
func twistDouble(dst, p *twistPoint) {
	var a, b, c, xPlusY, e, g, f, h fieldElem
	feSqr(&a, &p.x)
	feSqr(&b, &p.y)
	feSqr(&c, &p.z)
	feAdd(&c, &c, &c)
	feAdd(&xPlusY, &p.x, &p.y)
	feSqr(&e, &xPlusY)
	feSub(&e, &e, &a)
	feSub(&e, &e, &b)
	feSub(&g, &b, &a)
	feSub(&f, &c, &g)
	feAdd(&h, &b, &a)
	feMul(&dst.x, &e, &f)
	feMul(&dst.y, &g, &h)
	feMul(&dst.z, &f, &g)
	dst.ta = e
	dst.tb = h
	clearFieldElem4(&a, &b, &c, &xPlusY)
	clearFieldElem4(&e, &g, &f, &h)
}

// twistMixAddZ1 computes dst = p + q on a = -1 twisted Edwards where q has Z = 1
// (7M + 0S, complete on the odd-order subgroup <push(G)>). Safe when dst == p.
//
//ct:strict
//go:noinline
func twistMixAddZ1(dst, p *twistPoint, q *preTwistPointAffine) {
	var t1, yMinusX, yPlusX, a, b, c, d, e, f, g, h fieldElem
	feMul(&t1, &p.ta, &p.tb)
	feSub(&yMinusX, &p.y, &p.x)
	feAdd(&yPlusX, &p.y, &p.x)
	feMul(&a, &yMinusX, &q.yMinusX)
	feMul(&b, &yPlusX, &q.yPlusX)
	feMul(&c, &t1, &q.d2T)
	feAdd(&d, &p.z, &p.z)
	feSub(&e, &b, &a)
	feSub(&f, &d, &c)
	feAdd(&g, &d, &c)
	feAdd(&h, &b, &a)
	feMul(&dst.x, &e, &f)
	feMul(&dst.y, &g, &h)
	feMul(&dst.z, &f, &g)
	dst.ta = e
	dst.tb = h
	clearFieldElem4(&t1, &yMinusX, &yPlusX, &a)
	clearFieldElem4(&b, &c, &d, &e)
	clearFieldElem(&f)
	clearFieldElem(&g)
	clearFieldElem(&h)
}

// twistPull maps p on the twisted curve (-x^2 + y^2 = 1 - 39082*x^2*y^2) back to
// untwisted Edwards448 (x^2 + y^2 = 1 - 39081*x^2*y^2) via the dual isogeny
// satisfying twistPull(push(P)) = [4]P (3M + 4S).
//
//ct:strict
//go:noinline
func twistPull(dst *projPoint, p *twistPoint) {
	var c, d, xPlusY, e, f, g, z2, twoZ2, h fieldElem
	feSqr(&c, &p.x)
	feSqr(&d, &p.y)
	feAdd(&xPlusY, &p.x, &p.y)
	feSqr(&e, &xPlusY)
	feSub(&e, &e, &c)
	feSub(&e, &e, &d)
	feSub(&f, &d, &c)
	feAdd(&g, &d, &c)
	feSqr(&z2, &p.z)
	feAdd(&twoZ2, &z2, &z2)
	feSub(&h, &twoZ2, &f)
	feMul(&dst.x, &e, &h)
	feMul(&dst.y, &f, &g)
	feMul(&dst.z, &g, &h)
	clearFieldElem4(&c, &d, &xPlusY, &e)
	clearFieldElem4(&f, &g, &z2, &twoZ2)
	clearFieldElem(&h)
}

// ed448CombLookup selects ed448CombTable[(v&3)*8 + (idx&7)] into out and conditionally negates it
// when neg != 0, scanning all 8 entries in sub-table v&3 sequentially in constant time.
//
//ct:strict
//go:noinline
func ed448CombLookup(out *preTwistPointAffine, v, idx, neg uint8) {
	base := (v & 3) << 3
	idxMasked := idx & 7
	feZero(&out.yPlusX)
	feZero(&out.yMinusX)
	feZero(&out.d2T)
	for i := range uint8(8) { // ct:public-loop
		mask := kernels.Ed448WindowSelectMask(idxMasked, i)
		entryIdx := base | i
		for k := range 8 { // ct:public-loop
			out.yPlusX[k] |= ed448CombTable[entryIdx].yPlusX[k] & mask
			out.yMinusX[k] |= ed448CombTable[entryIdx].yMinusX[k] & mask
			out.d2T[k] |= ed448CombTable[entryIdx].d2T[k] & mask
		}
	}
	feCSwap(&out.yPlusX, &out.yMinusX, neg)
	var negD2T fieldElem
	feNeg(&negD2T, &out.d2T)
	feCMov(&out.d2T, &negD2T, neg)
	clearFieldElem(&negD2T)
}

type u112 struct {
	lo uint64
	hi uint64
}

//ct:strict
//go:noinline
func split4x28(x u112) [combV]uint32 {
	return [combV]uint32{
		uint32(x.lo & mask28),
		uint32((x.lo >> 28) & mask28),
		uint32(((x.lo >> 56) | (x.hi << 8)) & mask28),
		uint32((x.hi >> 20) & mask28),
	}
}

//ct:strict
//go:noinline
func add112(a, b u112, cin uint64) (u112, uint64) {
	s0, c0 := bits.Add64(a.lo, b.lo, cin)
	t1 := a.hi + b.hi + c0
	return u112{lo: s0, hi: t1 & mask48}, t1 >> 48
}

// recodeMLSBComb recodes an odd 446-bit scalar s into non-extended MLSB-set signed comb
// bitplanes (d, b1, b2, b3), each partitioned into V=4 chunks of E=28 bits, in constant time.
//
//ct:strict
//go:noinline
func recodeMLSBComb(s *scalar) (dChunks, b1Chunks, b2Chunks, b3Chunks [combV]uint32) {
	d := u112{
		lo: (s[0] >> 1) | (s[1] << 63),
		hi: ((s[1] >> 1) & mask47) | (uint64(1) << 47),
	}
	notD := u112{lo: ^d.lo, hi: (^d.hi) & mask48}

	s1 := u112{lo: (s[1] >> 48) | (s[2] << 16), hi: ((s[2] >> 48) | ((s[3] & 0xFFFFFFFF) << 16)) & mask48}
	s2 := u112{lo: (s[3] >> 32) | (s[4] << 32), hi: ((s[4] >> 32) | ((s[5] & 0xFFFF) << 32)) & mask48}
	s3 := u112{lo: (s[5] >> 16) | (s[6] << 48), hi: (s[6] >> 16) & mask48}

	u1, c1 := add112(s1, notD, 0)
	b1 := u112{lo: u1.lo ^ notD.lo, hi: u1.hi ^ notD.hi}

	u2, c2 := add112(s2, notD, c1)
	b2 := u112{lo: u2.lo ^ notD.lo, hi: u2.hi ^ notD.hi}

	u3, _ := add112(s3, notD, c2)
	b3 := u112{lo: u3.lo ^ notD.lo, hi: u3.hi ^ notD.hi}

	dChunks = split4x28(d)
	b1Chunks = split4x28(b1)
	b2Chunks = split4x28(b2)
	b3Chunks = split4x28(b3)
	clearU112x4(&d, &notD, &s1, &s2)
	clearU112x4(&s3, &u1, &u2, &u3)
	clearU112(&b1)
	clearU112(&b2)
	clearU112(&b3)
	return dChunks, b1Chunks, b2Chunks, b3Chunks
}

// scalarBaseMultCombHalf computes dst = twistPull([m]push(G)) = [4*m]G on untwisted
// Edwards448 in constant time for any canonical scalar m in [0, L-1].
//
//ct:strict
//go:noinline
func scalarBaseMultCombHalf(dst *projPoint, m *scalar) {
	isZero := scIsZero(m)
	isEven := uint8((1 ^ m[0]) & 1)
	var s, mNeg scalar
	for i := range 7 { // ct:public-loop
		s[i] = m[i]
	}
	scSubFromL(&mNeg, m)
	scCMov(&s, &mNeg, isEven)
	dChunks, b1Chunks, b2Chunks, b3Chunks := recodeMLSBComb(&s)

	var acc twistPoint          // ct:public-loop
	var sel preTwistPointAffine // ct:public-loop
	twistPointIdentity(&acc)

	// Peel e = 27 (combE - 1, no initial doubling needed), then e = 26 down to 0 across V = 4 sub-tables.
	for v := range uint8(4) { // ct:public-loop
		neg := uint8((1 ^ (dChunks[v] >> (combE - 1))) & 1)
		idxBits := ((b1Chunks[v] >> (combE - 1)) & 1) | (((b2Chunks[v] >> (combE - 1)) & 1) << 1) | (((b3Chunks[v] >> (combE - 1)) & 1) << 2)
		ed448CombLookup(&sel, v, uint8(idxBits&7), neg)
		twistMixAddZ1(&acc, &acc, &sel)
	}
	for step := uint8(1); step < 28; step++ { // ct:public-loop
		e := uint8(combE-1) - step
		twistDouble(&acc, &acc)
		for v := range uint8(4) { // ct:public-loop
			neg := uint8((1 ^ (dChunks[v] >> e)) & 1)
			idxBits := ((b1Chunks[v] >> e) & 1) | (((b2Chunks[v] >> e) & 1) << 1) | (((b3Chunks[v] >> e) & 1) << 2)
			ed448CombLookup(&sel, v, uint8(idxBits&7), neg)
			twistMixAddZ1(&acc, &acc, &sel)
		}
	}

	var negX, zero, one fieldElem
	feNeg(&negX, &acc.x)
	feCMov(&acc.x, &negX, isEven)
	twistPull(dst, &acc)
	feZero(&zero)
	feOne(&one)
	feCMov(&dst.x, &zero, isZero)
	feCMov(&dst.y, &one, isZero)
	feCMov(&dst.z, &one, isZero)

	clearScalar(&s)
	clearScalar(&mNeg)
	clearU32x4(&dChunks)
	clearU32x4(&b1Chunks)
	clearU32x4(&b2Chunks)
	clearU32x4(&b3Chunks)
	clearFieldElem(&negX)
	clearTwistPoint(&acc)
	clearPreTwistPoint(&sel)
}

// scalarBaseMultComb computes dst = [k]G on Edwards448 in constant time using the
// precomputed MLSB-set comb on the 4-isogenous twisted Edwards curve.
//
//ct:strict
//go:noinline
func scalarBaseMultComb(dst *projPoint, k *scalar) {
	var kRed, m scalar
	scReduce7(&kRed, k)
	scDiv4ModL(&m, &kRed)
	scalarBaseMultCombHalf(dst, &m)
	clearScalar(&kRed)
	clearScalar(&m)
}

// ScalarBaseMultX448 computes the RFC 7748 X448 basepoint multiplication
// dst = X448(scalarBytes, 5) in constant time using the shared twisted-Edwards comb
// and the RFC 7748 4-isogeny u = (y / x)^2 mod p.
//
//ct:strict
//go:noinline
func ScalarBaseMultX448(dst, scalarBytes *[56]byte) {
	var k [56]byte
	for i := range 56 { // ct:public-loop
		k[i] = scalarBytes[i]
	}
	k[0] = kernels.X448ClampLow(k[0])
	k[55] = kernels.X448ClampHigh(k[55])

	var m scalar
	scFromClampedX448Div4(&m, &k)
	scSubLOnce(&m)

	var pt projPoint // ct:public-loop
	scalarBaseMultCombHalf(&pt, &m)

	var xInv, r, u fieldElem
	feInv(&xInv, &pt.x)
	feMul(&r, &pt.y, &xInv)
	feSqr(&u, &r)
	feToBytes(dst, &u)

	clearBytes56(&k)
	clearScalar(&m)
	clearProjPoint(&pt)
	clearFieldElem(&xInv)
	clearFieldElem(&r)
	clearFieldElem(&u)
}
