package ed448

import (
	"math/bits"

	"gosuda.org/pqc/internal/kernels"
	"gosuda.org/pqc/internal/subtleext"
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

func clearTwistPoint(p *twistPoint) {
	subtleext.ClearU64(p.x[:])
	subtleext.ClearU64(p.y[:])
	subtleext.ClearU64(p.z[:])
	subtleext.ClearU64(p.ta[:])
	subtleext.ClearU64(p.tb[:])
}

func clearPreTwistPoint(p *preTwistPointAffine) {
	subtleext.ClearU64(p.yPlusX[:])
	subtleext.ClearU64(p.yMinusX[:])
	subtleext.ClearU64(p.d2T[:])
}

// twistDouble computes dst = 2*p on a = -1 twisted Edwards in split extended
// coordinates (3M + 4S). Safe when dst == p.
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
}

// twistMixAddZ1 computes dst = p + q on a = -1 twisted Edwards where q has Z = 1
// (7M + 0S, complete on the odd-order subgroup <push(G)>). Safe when dst == p.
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
}

// twistPull maps p on the twisted curve (-x^2 + y^2 = 1 - 39082*x^2*y^2) back to
// untwisted Edwards448 (x^2 + y^2 = 1 - 39081*x^2*y^2) via the dual isogeny
// satisfying twistPull(push(P)) = [4]P (3M + 4S).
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
	for k := range 8 { // ct:public-loop
		negD2T[k] = 0
	}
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

	return split4x28(d), split4x28(b1), split4x28(b2), split4x28(b3)
}

// scalarBaseMultCombHalf computes dst = twistPull([m]push(G)) = [4*m]G on untwisted
// Edwards448 in constant time for any canonical scalar m in [0, L-1].
func scalarBaseMultCombHalf(dst *projPoint, m *scalar) {
	isZero := scIsZero(m)
	isEven := uint8((1 ^ m[0]) & 1)

	var s, mNeg scalar
	s = *m
	scSubFromL(&mNeg, m)
	scCMov(&s, &mNeg, isEven)

	dChunks, b1Chunks, b2Chunks, b3Chunks := recodeMLSBComb(&s)

	var acc twistPoint
	var sel preTwistPointAffine
	twistPointIdentity(&acc)

	// Peel e = combE - 1 (no initial doubling needed), then e = combE - 2 down to 0.
	for v := range uint8(combV) { // ct:public-loop
		neg := uint8((1 ^ (dChunks[v] >> (combE - 1))) & 1)
		idxBits := ((b1Chunks[v] >> (combE - 1)) & 1) |
			(((b2Chunks[v] >> (combE - 1)) & 1) << 1) |
			(((b3Chunks[v] >> (combE - 1)) & 1) << 2)
		ed448CombLookup(&sel, v, uint8(idxBits&7), neg)
		twistMixAddZ1(&acc, &acc, &sel)
	}
	for step := uint8(1); step < combE; step++ { // ct:public-loop
		e := uint8(combE-1) - step
		twistDouble(&acc, &acc)
		for v := range uint8(combV) { // ct:public-loop
			neg := uint8((1 ^ (dChunks[v] >> e)) & 1)
			idxBits := ((b1Chunks[v] >> e) & 1) |
				(((b2Chunks[v] >> e) & 1) << 1) |
				(((b3Chunks[v] >> e) & 1) << 2)
			ed448CombLookup(&sel, v, uint8(idxBits&7), neg)
			twistMixAddZ1(&acc, &acc, &sel)
		}
	}

	var negX fieldElem
	feNeg(&negX, &acc.x)
	feCMov(&acc.x, &negX, isEven)

	twistPull(dst, &acc)

	var id projPoint
	pointIdentity(&id)
	pointCMov(dst, &id, isZero)

	subtleext.ClearU64(s[:])
	subtleext.ClearU64(mNeg[:])
	subtleext.ClearU32(dChunks[:])
	subtleext.ClearU32(b1Chunks[:])
	subtleext.ClearU32(b2Chunks[:])
	subtleext.ClearU32(b3Chunks[:])
	subtleext.ClearU64(negX[:])
	clearTwistPoint(&acc)
	clearPreTwistPoint(&sel)
}

// scalarBaseMultComb computes dst = [k]G on Edwards448 in constant time using the
// precomputed MLSB-set comb on the 4-isogenous twisted Edwards curve.
func scalarBaseMultComb(dst *projPoint, k *scalar) {
	var kRed, m scalar
	scReduce7(&kRed, k)
	scDiv4ModL(&m, &kRed)
	scalarBaseMultCombHalf(dst, &m)
	subtleext.ClearU64(kRed[:])
	subtleext.ClearU64(m[:])
}

// ScalarBaseMultX448 computes the RFC 7748 X448 basepoint multiplication
// dst = X448(scalarBytes, 5) in constant time using the shared twisted-Edwards comb
// and the RFC 7748 4-isogeny u = (y / x)^2 mod p.
func ScalarBaseMultX448(dst, scalarBytes *[56]byte) {
	var k [56]byte
	copy(k[:], scalarBytes[:])
	k[0] = kernels.X448ClampLow(k[0])
	k[55] = kernels.X448ClampHigh(k[55])

	var m scalar
	scFromClampedX448Div4(&m, &k)
	scSubLOnce(&m)

	var pt projPoint
	scalarBaseMultCombHalf(&pt, &m)

	var xInv, r, u fieldElem
	feInv(&xInv, &pt.x)
	feMul(&r, &pt.y, &xInv)
	feSqr(&u, &r)
	feToBytes(dst, &u)

	subtleext.Clear56(&k)
	subtleext.ClearU64(m[:])
	clearProjPoint(&pt)
	subtleext.ClearU64(xInv[:])
	subtleext.ClearU64(r[:])
	subtleext.ClearU64(u[:])
}

// Precomputed 32-entry (V=4 x 8) MLSB-set comb table over G' = push(G) on
// -x^2 + y^2 = 1 - 39082*x^2*y^2. Entry ed448CombTable[v*8 + idx] stores affine
// [2^(v*28) * (1 + b1*2^112 + b2*2^224 + b3*2^336)] G' where idx = b1 | (b2<<1) | (b3<<2).
// Total size: 32 * 192 B = 6 KiB.
var ed448CombTable = [combV * combTableSize]preTwistPointAffine{
	{
		yPlusX: fieldElem{
			0x6079b4dfdd4a65, 0x0c1e3ab470a1c8, 0x44d73f48e5199b, 0xd0452714141818,
			0x4c74c393d5242b, 0x24080526437050, 0xd48d06c13078ca, 0x0508de14f04286,
		},
		yMinusX: fieldElem{
			0x6079b4dfdd4a64, 0x0c1e3ab470a1c8, 0x44d73f48e5199b, 0xd0452714141818,
			0x4c74c393d5242d, 0x24080526437050, 0xd48d06c13078ca, 0x0508de14f04286,
		},
		d2T: fieldElem{
			0xdf1c4564ea331a, 0x61d62834161d17, 0x3ecf13b4796719, 0xda5ff1da720e7c,
			0xc217b6d342cfe6, 0xae3e60d92d1368, 0xeaafcdf0965bf0, 0x55ffa716590db7,
		},
	},
	{
		yPlusX: fieldElem{
			0xc8d2cffcfc9275, 0x790c36586db2d3, 0x61fd0d2cbc5eda, 0xbf81dca08e63e9,
			0xfbd9cb2a4d3343, 0x4fb65b93ecae25, 0x446675e4438d48, 0x2dedb1f7f8e9a5,
		},
		yMinusX: fieldElem{
			0xd82cd7d82c3714, 0x813cf1c12b436f, 0xa7595660ee54c2, 0x7fd25cb1716d3e,
			0x9fefff7774ee32, 0xb22b52300d5152, 0x594d11437c9c71, 0x816ddeac126670,
		},
		d2T: fieldElem{
			0x12a82011eb0305, 0x6d1ad81f4e8f2e, 0x48162088750f4c, 0x13677d639adb07,
			0x727bf470db839d, 0x520954fe1cf1e8, 0xf2fdcb52d6ec78, 0xdc0feb44eab545,
		},
	},
	{
		yPlusX: fieldElem{
			0xfc3d29a2f61826, 0x507c04731c897b, 0x21ec5aa3a0645b, 0xea1fe6798c5d42,
			0xd024b8feda60f8, 0xdc44fbc6a2be38, 0xc27aa97c759359, 0xfea369f2a7da62,
		},
		yMinusX: fieldElem{
			0x19c813cfa7bb5c, 0xe63549ecfe4a1f, 0x6160289fc6d921, 0x103d5948344f81,
			0xf9efd5842071df, 0xd1814ccb2da730, 0x7ada6569609203, 0x12a36a46fdb012,
		},
		d2T: fieldElem{
			0xdfb274f71977cd, 0xbb7efbfddd51f7, 0x1aee65182f2311, 0x30aeec99c42ca3,
			0xc19e4c9bc7042d, 0x51883f7514b788, 0x51f1ff968660d1, 0xb62576fe876755,
		},
	},
	{
		yPlusX: fieldElem{
			0x000fdea4d9874e, 0xe48b18c895b525, 0xe5d308bb1b0220, 0xee1184093e1cd3,
			0xdc83d5ddd6806e, 0xcdc8c6d8694e55, 0xe39a0aba09fbeb, 0xf664cdbcb74570,
		},
		yMinusX: fieldElem{
			0xe2b1603cf20e1f, 0xcbc7532b995e16, 0x9c53e4545019ff, 0x2e9820dd235a9d,
			0xd698d6c9d9f9db, 0xd021c5a29ba6d3, 0xb66991aca0ef5b, 0x3baadb09e2ce17,
		},
		d2T: fieldElem{
			0xddde24750a49c4, 0xb8426d97e702c6, 0x869840ee2c727a, 0x4a04d2ab26cd83,
			0x8af1b0621211ea, 0xb057536767d558, 0xdffd354b078d63, 0xccd25b9dff5649,
		},
	},
	{
		yPlusX: fieldElem{
			0x75ca4617944800, 0x2e37c21382fc9c, 0x9eedc36d1bead1, 0xda79252ec2519b,
			0xd1a4c8421cf128, 0x595199bd2d4b90, 0x4e7d5d8c599a0d, 0xaef30cf6b8f3b6,
		},
		yMinusX: fieldElem{
			0x8516f751a42f02, 0x92604fe068c853, 0x91bce9d60a1b4f, 0x0d3d6b09a79529,
			0x7575ff6796134f, 0xa4f290b9cbb6f8, 0xbd93cfce52c3cc, 0x561e04a28a1c10,
		},
		d2T: fieldElem{
			0x3f1249cc4fd067, 0xfff25f8ea54577, 0x5294f6438cf7b0, 0x1c838cee105833,
			0xfb07b226a8e0ba, 0xd3037e0b0e8371, 0x67c572fc8a9098, 0xfec6fb7d69e219,
		},
	},
	{
		yPlusX: fieldElem{
			0xe54ad7e6b9be86, 0xe0ef9289762a75, 0x55136e44c0295e, 0xc10ae2e74fa727,
			0x5d2a5de51f1196, 0xb4d96f4aaab398, 0x1ac0054d14221b, 0x56995f9f276130,
		},
		yMinusX: fieldElem{
			0x40714f25519b09, 0x5a3672d99c4b81, 0x2cbbbcd308f2ed, 0xe2730d35b75740,
			0x92b3d4969d5975, 0x6c92b2533e2c4d, 0x5b528a494ff737, 0x78a6ce16a2b1da,
		},
		d2T: fieldElem{
			0x1184b0c24317a4, 0x9e1434dedc0ce0, 0x39fa7af28986ba, 0x6a2b88a39a9cdf,
			0x5328b4956336eb, 0xdd66a9a85000f6, 0xce5b30e00709da, 0x08cff72e40427b,
		},
	},
	{
		yPlusX: fieldElem{
			0x121706b01d0841, 0x549d9b0b15af6e, 0xe63eff119fee4b, 0x71e5fea57b5b2e,
			0xc4c7c7bf5f1d6a, 0xf01c2d63c863eb, 0x720857a4a734c1, 0x0b6e7bef1348fb,
		},
		yMinusX: fieldElem{
			0x0376f2d4664963, 0x1f41604b34fee5, 0x25d971496817a7, 0x2b3eb3f277b1dd,
			0x0e55727647c82a, 0x1dce9ef07d810f, 0x5c3938c2f0bf1f, 0x74fa5c06b764de,
		},
		d2T: fieldElem{
			0xe708582e1898e3, 0x7dc73552d27328, 0xc10d135caee6e9, 0x73148b4440244c,
			0xdecf0d5c905e85, 0x8f5a4a1a262ec4, 0x63cf9dd2192bea, 0x97b0d1e35da0da,
		},
	},
	{
		yPlusX: fieldElem{
			0x6234d51d8f7e2d, 0xaf921936175ec6, 0x63f9cefe691f00, 0xdcbf9ef339b38f,
			0x495db7b2b454e4, 0x95585c887cd8ad, 0xe74c10b8b36f6c, 0x38a154da6c91ce,
		},
		yMinusX: fieldElem{
			0xbf32ef888a8a0a, 0x8e9570ec596a47, 0xfe1d5e3c51cde1, 0x2bd573236658ec,
			0x0ff9f91d032b74, 0x659210215d48ce, 0xbf8afed0b78a7c, 0x5619d53fe9c7b1,
		},
		d2T: fieldElem{
			0x9f74e75cd0b708, 0xcc881d7ff97ace, 0x795911a37c6119, 0xf5e7a13af8b6d2,
			0x1f5888fd515d04, 0x06d358c37c7421, 0x35a7777c63db39, 0x5f2e68960836d2,
		},
	},
	{
		yPlusX: fieldElem{
			0xdefd0859ba6681, 0xdb9271c2e946b7, 0x73bc4787e5d6da, 0xd918433b9a1b31,
			0x2220fe535759a4, 0xc8feadb9ee52a4, 0x81704b394807ec, 0xde0beb50946683,
		},
		yMinusX: fieldElem{
			0x8f5ce2107efe1a, 0x6bac0365835003, 0x7326eacaaef447, 0x2f3442432cf5da,
			0x0f83c05fd64124, 0x20c96de83c18db, 0x3ac5a2a7199eb5, 0x81f81fda974c8f,
		},
		d2T: fieldElem{
			0x47af65825a95ba, 0xc320e747e0e4d6, 0xfcc253f0b12964, 0x2bae00775f3e9e,
			0x7be75cadccd8a5, 0xde5f485a579997, 0xc4834e8bffc904, 0xb353f63fe32e1e,
		},
	},
	{
		yPlusX: fieldElem{
			0x0c3b4ee1769ad4, 0x750493099df9b5, 0x94e41fbf42066c, 0x4ca8dd0353aa4e,
			0xc1aeb3deae53aa, 0x9bbfe91632f0c6, 0x3373a822559828, 0xf5441bfc796b96,
		},
		yMinusX: fieldElem{
			0x307e4fc622c211, 0x3400e08c1b92c7, 0x750261531a5998, 0x71014588004a8f,
			0x5f9cf2a4ded394, 0xd0fd29fd7957d4, 0x76ba92a867c23e, 0x435e21c7b11e42,
		},
		d2T: fieldElem{
			0x0d96fa82363b21, 0xaa13588d1969cf, 0x1f558534da5845, 0x7887699f0d1dfb,
			0x6a5ea41a1b5b29, 0xda91def654b02a, 0x386997be804e36, 0xe15bd1c25f5d96,
		},
	},
	{
		yPlusX: fieldElem{
			0xa497e76f3ebb1a, 0xc0ff0063b278f2, 0x3906be59cfa2b5, 0xaca932e4343e0f,
			0x5b10194bcf7d62, 0x77c01ed21998f6, 0x5059f06463fe1a, 0x1fd045e0ce278a,
		},
		yMinusX: fieldElem{
			0x8853b5b6a1c51e, 0x32f61a4169d51d, 0xba12975fb837ab, 0x591652699535ce,
			0x51ff33b9158e76, 0xa0d356b812460b, 0x9e20052f61bdc9, 0x6174566003ddbb,
		},
		d2T: fieldElem{
			0x2fb01eda395861, 0xf8a4d84640559f, 0x678c67ef965423, 0x00e8f96d947f13,
			0x8df082daaef5d6, 0x9e239ee2bea498, 0x8d9bc9f894f59b, 0x16e21931daa19f,
		},
	},
	{
		yPlusX: fieldElem{
			0x59e95fe08f6cd2, 0xb3d5c728b4b447, 0x50bd0e2975002a, 0x969485bc6586a9,
			0xebe7f0dfaa33ee, 0xe0c57fd7bcc37f, 0xe67ea02f8bd372, 0xe10516875dd3a7,
		},
		yMinusX: fieldElem{
			0xdbaba1c15a6837, 0xe3efaf6cb74186, 0x8f468cb93e8db0, 0x131f285b04e8c6,
			0x22716dbca51f86, 0x73092882af6e48, 0xae019b873d8731, 0xab4d0b7dbea8f8,
		},
		d2T: fieldElem{
			0x19dc6f388c1c7e, 0x1846dbb49b019d, 0x37ab3e4aba7a4f, 0xa75d811ba14cb9,
			0x3cc3ad1a659c30, 0x4f4aac22a0d5c8, 0x7faa95039e74cc, 0x4ed065037f61e9,
		},
	},
	{
		yPlusX: fieldElem{
			0xd710ec7ffbd67a, 0x7f851a7245c366, 0xfca346698a2a21, 0x6a2ad58501a4e0,
			0x15f722861816e6, 0x3903a7a52c4768, 0xbed382138d6468, 0x18f1aed095e6c3,
		},
		yMinusX: fieldElem{
			0x7a0f999327a340, 0x433574acd2497c, 0xde156b9afb90b5, 0x62135679147e08,
			0xf615d5b013b0bd, 0xc0e69d9bc5f7cf, 0xcf3e52700e0652, 0x277737d5b8b04d,
		},
		d2T: fieldElem{
			0xd5e119385592a5, 0x22179bbf5b7d3b, 0xd4f4ad655089f1, 0x3b717a6d15ca7e,
			0xc5992e9f951af5, 0xc4d7fa7eb7b57d, 0xc60219523d9aca, 0x41d4b9fa676d03,
		},
	},
	{
		yPlusX: fieldElem{
			0x1c35cb5de657c3, 0x85d949e8a38155, 0xf86f6f163cfd45, 0x59a55d2099d54e,
			0xa84331835c1f5b, 0x098f5113ddf213, 0xcc6d5afb486597, 0x16d5e0923a32ed,
		},
		yMinusX: fieldElem{
			0xe1372caf83b490, 0xdafefce4a569fe, 0x912bd41af98234, 0xf070651eafa378,
			0x378ad1ccb15a14, 0x711899556d1adf, 0xaa0bea516cb354, 0xf7d56f9544c609,
		},
		d2T: fieldElem{
			0x491cda0934a363, 0x44497c6e2bfc63, 0x228bcba0d3f285, 0xafe4905cec0292,
			0x4c9efbbca9b1f6, 0x86f85f95e91875, 0xfc03ccfcc1d7f4, 0x81a1d6f5f66b8a,
		},
	},
	{
		yPlusX: fieldElem{
			0x736884cb50be8f, 0x0a98c5a4b68162, 0xdb7b84ffbc02bc, 0x4468dacc76db70,
			0xa51ce575632540, 0x99648eebc5b84f, 0xa055ae6b54e6cd, 0x3fb563de8d59a7,
		},
		yMinusX: fieldElem{
			0x0df864a8a709bd, 0xadeb84a78b6432, 0xd7bbc778cf0229, 0x447ef74a5eefb6,
			0x244358681c147c, 0xfa4ee7391922da, 0x377f1cfd0f4c71, 0xc1959cb8af31cc,
		},
		d2T: fieldElem{
			0x768e3b059b4dd1, 0x307d068b243ba5, 0xf54c6a52aa6efd, 0x0fd86a2d67022a,
			0x41f2447bd27dfd, 0x5afb1fc951c429, 0xc5b792e70f160c, 0x0a69c58a822fd3,
		},
	},
	{
		yPlusX: fieldElem{
			0x9de17be9bbc082, 0xb47628e9d8f3c4, 0xba79ea5f6355dc, 0xea22c39c8bb8a8,
			0x03c54521ed691b, 0x7039f90c49c832, 0xe0dec01f7c4cd0, 0xc92e54b5ad13ce,
		},
		yMinusX: fieldElem{
			0x9d6b4d591aae8d, 0xf142482f002a1d, 0xfce849f447e6da, 0x087f6a127c053f,
			0xfd9edbb30e18f9, 0x61e22b60b9e9ea, 0x06ecc2b08d5f52, 0x78e4b8526aca68,
		},
		d2T: fieldElem{
			0x2cdee3ce08a883, 0xbe1eb8970f98bd, 0x1d9f778b596d93, 0x5bdaf1324d8109,
			0xeb31756a65127b, 0xfaa92efde62e2d, 0x1d4ff418336384, 0x1a8ce481d70e32,
		},
	},
	{
		yPlusX: fieldElem{
			0x1149f02d02f667, 0x30a42b0f16a182, 0xae56a8c9e4e5f6, 0x4e0df64a23c787,
			0x69b71c7ec75d40, 0x78d9098a471322, 0x02ea2b0b14eedc, 0xf8054a4c4d0e19,
		},
		yMinusX: fieldElem{
			0x4c5df2e6e9c109, 0x3edf2f5b51450d, 0x0a01b8f72b0680, 0x84c1923c181675,
			0xb46b36a7228c58, 0xa54cccdc4a0943, 0x170b27f8812929, 0x4fbe2525b6b243,
		},
		d2T: fieldElem{
			0x95d290fde38f04, 0x481c741aa26451, 0x7a20dda4d217e3, 0x93b3c843c7ec94,
			0x0c0b8d2e20342b, 0x9f537d6d53f181, 0xdf697ecd76350a, 0x0e8be18ab87901,
		},
	},
	{
		yPlusX: fieldElem{
			0x700abd6fde68d7, 0xf200884813e840, 0xae513915eb4481, 0x0fbaa2fa5fc32e,
			0xdea0db7bf96118, 0x4352835fa600a7, 0x69bf370af44367, 0x9a37b3324ab884,
		},
		yMinusX: fieldElem{
			0xc841d184aa3e77, 0x444be77605286f, 0xb975cd92f55ac9, 0xadf3206dd70d93,
			0x415b6eec06ef9c, 0x7b921da68a91dc, 0x1540c27fc2c897, 0x3fb110670ff1e1,
		},
		d2T: fieldElem{
			0x5418b7d5652e13, 0x24c5b2898b4f31, 0x914fbc34dc2397, 0x55cef8c1045af3,
			0xc912bde0d045fe, 0x4ab5543397f252, 0x82035af2cfd188, 0x07e0996a654552,
		},
	},
	{
		yPlusX: fieldElem{
			0x6a51f371e451df, 0x4a68d21f422767, 0x80a0d0a2f1838f, 0xe905596927a0d3,
			0x5aecde02919bf0, 0x18a6e967343979, 0xb6e93d71e1a916, 0x1b51f5b6a59ac2,
		},
		yMinusX: fieldElem{
			0x8448d7efd3e6c8, 0x0652db7b3ec844, 0x3207449023e932, 0x6129caa438a35b,
			0xbe2e4b37579d42, 0xa19496d0930b04, 0xdec2bd1b2c851a, 0x6dc813ecd7e329,
		},
		d2T: fieldElem{
			0x5f75b0ea7a24fe, 0xcc6cc3e148aeff, 0xec0ccd0e970e48, 0x9ebe9b210ecfc4,
			0xe456275e937762, 0x8955d52650f18c, 0x15c223edf658f0, 0xe1ed8338d3bfd7,
		},
	},
	{
		yPlusX: fieldElem{
			0x61b20227e3edb9, 0xfe8fec469ebb7a, 0x1f86a5615d013e, 0xf0e6c57e6f3007,
			0xb890f70f537b24, 0x4afb0edabc54ca, 0x05037377b9ead3, 0x82097378ba2d3b,
		},
		yMinusX: fieldElem{
			0x3425bf313d8936, 0x7b9a18738753cc, 0x9d4230f8d9a993, 0x3e58d278480b1c,
			0xf86e335b68598c, 0x4cc096af72fe17, 0xcae281280e520b, 0xa7aff3e701f585,
		},
		d2T: fieldElem{
			0x2a645ee8839ecb, 0x96650ba3676d7b, 0x268306aaffbcbb, 0xc386d548dc1412,
			0x6161b924e66bb5, 0x5b1898d7f03b79, 0xf46bbedd96d83d, 0xe0cee7030aa930,
		},
	},
	{
		yPlusX: fieldElem{
			0xaff8620b854e17, 0x0c9253067559ba, 0xe539d5849d4bdf, 0x4afa464c84bf3e,
			0xacf875c1c094fc, 0x8f1120e9fcd308, 0x32edf8ac5712eb, 0xbb8d1f279fa633,
		},
		yMinusX: fieldElem{
			0x59fe42305a582e, 0x2bc4f98e6f26fa, 0xf2dd9469497614, 0xa3c0579fd259cf,
			0xb29bb4a383877c, 0xad676bc9f694f5, 0xc734b954d7d514, 0xc86e9845682dc3,
		},
		d2T: fieldElem{
			0x31daf7a6612c01, 0xa5b565151f4541, 0x5b0d16fd0b11ed, 0x468ca8920ff77f,
			0x4619a807967dc8, 0x033a8f0a841507, 0x4bc7f1630e3c1f, 0xc1a8133b5f7bb6,
		},
	},
	{
		yPlusX: fieldElem{
			0xfd6dc9d5a683aa, 0x8c466ec63e4b06, 0x559d024af32160, 0x334c2be77b3563,
			0xe120515338b01c, 0xea5e9fec0c466e, 0xab390835a9d9ad, 0x890fab2bcd5f63,
		},
		yMinusX: fieldElem{
			0xaa986c282f2d07, 0x82a92b8165cbe3, 0x4f174d91c6dda9, 0x5d25627142b5a5,
			0x34ba2c7dcb889a, 0xf02f5fce48e251, 0x7e5ff56452b7aa, 0x83c195779e1f97,
		},
		d2T: fieldElem{
			0x242b629e8ec602, 0x4d16a4a8d3d92b, 0xd4c1926b820571, 0xd647e2d0dcde6a,
			0x4b88e9306597aa, 0xcb32f3fa8d1714, 0x0a0bf5e4f55ada, 0xc5055f846b85f3,
		},
	},
	{
		yPlusX: fieldElem{
			0x8ad570b21b53b2, 0xd220b0c7ae9bbb, 0xeebaf65c37ac85, 0x04cf945c2f5fc1,
			0x094d0d37d88cdb, 0xcdc48c7cdb1f83, 0xe51e4ca1e5219f, 0x70b5c40785cd2c,
		},
		yMinusX: fieldElem{
			0x02600b60f3587d, 0x58b1f839bb2192, 0x84c5393d804418, 0x05a9746cd92a84,
			0xdf134e65e0b894, 0x3fc38d546bc41c, 0x9d87a241445573, 0xe9fbd440476396,
		},
		d2T: fieldElem{
			0xa8ced5ea57156e, 0x6a95f19f15bee8, 0xd88106f53d2dc2, 0x66fcd3fcc7bfd5,
			0x661dd024cbdac3, 0xba9a5aad4b1e9d, 0x494c74e954892a, 0xedbf348eca201f,
		},
	},
	{
		yPlusX: fieldElem{
			0xb59a3199a55eac, 0x8c5d6a5298eb7c, 0x4270aa934d4e33, 0xd394e5260e2874,
			0xea1cf09bfe7427, 0x9317c786d011bb, 0xfdba17d5a642bf, 0x2f8b9cac9968b5,
		},
		yMinusX: fieldElem{
			0x2e04de616f3aad, 0x36535eb09c6cc5, 0xdd519072c4a290, 0xce1ec0ba83e295,
			0x66659baa15f9c5, 0xb5d5565ec71f70, 0xd0f231774dfa90, 0xc2ff973085d603,
		},
		d2T: fieldElem{
			0x8b4cf1548e3fc3, 0x6e813c0a6f9d3d, 0x350930d75d11c8, 0x5249a1f8cb40d8,
			0x27db23b893244e, 0x6aaeb89e5b1023, 0x3e6f57f0b5b0f2, 0x6235a0627739c2,
		},
	},
	{
		yPlusX: fieldElem{
			0x4df72e8748a9a1, 0xa92d7794a5552e, 0x34921326e6f9fd, 0xf81666129f246a,
			0x3c3e466a2b9b23, 0x72da61c17932cc, 0x0da28fb1f87d3b, 0xc16f61f1ae7b7b,
		},
		yMinusX: fieldElem{
			0xf5a46fb5897686, 0x5152103c4cdd37, 0xf4a4d3f8acd18e, 0xf2f42b6e82dd52,
			0x9fd5fc41126b05, 0x338071353d3d57, 0xc86e4214c95204, 0x411b1ffa9e1db3,
		},
		d2T: fieldElem{
			0x6aea9c45ed3def, 0x7f1b659b71bb13, 0x29b2bd3ada416a, 0x8eb82f83f920f0,
			0x91d7c89ce7ad6f, 0xd1027483cd961f, 0x93490c713850fd, 0xa205643a24ee48,
		},
	},
	{
		yPlusX: fieldElem{
			0x8d47755c8d2ba1, 0xcef544734b054e, 0x37d68098950820, 0x4f5284e3e6dff9,
			0xe537888d0a4901, 0x74340c40ca38f9, 0x77cb1d5e0a0877, 0x3e373a2be58c11,
		},
		yMinusX: fieldElem{
			0xc8f9a7230a7ec7, 0x109628b41ec202, 0x9ec94d6a53a77e, 0x0ff7fa31c81ebf,
			0xce650ff49cde33, 0x104eb8ac5dcf6a, 0x6b80fd634ff54c, 0xf083ffaf792393,
		},
		d2T: fieldElem{
			0x6b33f734bdfc7c, 0x3e56055d0434ac, 0x46c60038b77e08, 0x32bf4689fb944b,
			0x3c3e6537c97b48, 0x8cf027fc518c59, 0xad1d4d617ba801, 0x0e111de0b95dd3,
		},
	},
	{
		yPlusX: fieldElem{
			0x53f7b29b58f8ce, 0xb7d5045a749e29, 0xcbbc486e6250f6, 0xb91b4409b0071a,
			0xc548419f8839bd, 0xd7fd115f731fa0, 0x5fe4db34eb1850, 0x3406124cbb7908,
		},
		yMinusX: fieldElem{
			0xf1cc3d113e5345, 0xa244554153c68e, 0xfc6988a7a3534e, 0xa731070a93c935,
			0x2ecf3c7f8a2133, 0x0f1650fdd0c355, 0x7199128157967b, 0x9329bc963a444e,
		},
		d2T: fieldElem{
			0xabb20a033a6605, 0x66e65634a510c8, 0xc308a55f309f87, 0xe805d6e508c8ae,
			0xe574f4b8c461ea, 0x0722d084049f24, 0xb8849ef77c3420, 0xc53406b1d3db1a,
		},
	},
	{
		yPlusX: fieldElem{
			0x201e994d5de345, 0x07e739d12135c2, 0x388b4fd7509d80, 0x13d940b27f90b4,
			0xdaad284ac41d33, 0xc1e4e26f0495d7, 0xc8e7453998bf74, 0x1c8ce4ad903dfc,
		},
		yMinusX: fieldElem{
			0xba32af7db148c2, 0xcc99570cabbdc2, 0x6f2b0e6b8ec43f, 0x22086c42d6c10d,
			0x468ba69533011d, 0xae6b7b9b5f4995, 0x9f6e0113fa6da5, 0x75dfca755e3e3d,
		},
		d2T: fieldElem{
			0xb5b395d219f7c8, 0x29cc377fa569bc, 0xc14a0edb40cc52, 0x6a9eb25b3f94a6,
			0xfe80c5ee85a296, 0xae63ea23c6b54f, 0xcd9933b60c2cc4, 0xe245280729a3f9,
		},
	},
	{
		yPlusX: fieldElem{
			0x9ba1d60b3a50db, 0x72eba20df7b510, 0xf9c149f9db8fdd, 0xac3fdffef7ef2a,
			0xd8f0dd58a8a418, 0xc9052d929f786b, 0x470e16e06c3b62, 0xc8d25918555de1,
		},
		yMinusX: fieldElem{
			0x8666edc40aa2af, 0x0e3938e48b6be9, 0x25f598ec9017ea, 0x36e998e3f44b74,
			0x06d94469534243, 0xcd01d3338c58d1, 0x59fb3b003841b0, 0x6ea54685b2ae6e,
		},
		d2T: fieldElem{
			0xff7f1d85cce18a, 0x0acbd16295954a, 0x8a6ba5df4c9786, 0xe48217d48d616a,
			0xbc616a050929d2, 0x8769cdb0b10115, 0x99713b6726ef75, 0x58c0114b224406,
		},
	},
	{
		yPlusX: fieldElem{
			0xc76921ac0fcc76, 0x801011303f3baa, 0xb44fde50cbd1cb, 0x2a51a0885619fd,
			0x403207fb7cd927, 0x1ee1fba30bccb2, 0xa75b5cffec71b2, 0x1570a42c50c0f9,
		},
		yMinusX: fieldElem{
			0x8ce1b673d4336f, 0x182e1c5647ebc4, 0x31da1fc9e61167, 0x2598d5606ce3a1,
			0xb79a9bc640088d, 0xbccc68a193964f, 0xb89a3d8b7f8f84, 0x435882b4444c55,
		},
		d2T: fieldElem{
			0x03e1501d8dbc61, 0x8e4197f44e992d, 0xe4b098175ba32a, 0xcee7307de755cf,
			0xf5a7dc2b1a788a, 0x16f6d3d38075f0, 0x6b7f28098dffc4, 0xa2bb415981c31e,
		},
	},
	{
		yPlusX: fieldElem{
			0x9eab7eb968bd77, 0xca355b3640bc19, 0xf21f40dadb0252, 0x17f585e9714505,
			0xebdb36ad8fc667, 0x14db88dae0f665, 0x413ebfb22e04af, 0x9cbbedecab9df0,
		},
		yMinusX: fieldElem{
			0xe709a76788ef2d, 0xe688f8845f4524, 0x20582ef42e42d9, 0x31898a5fffb3bf,
			0x2a194a0d64846a, 0x3e34c187b21f6d, 0x4d4d26ba36e6f8, 0xbbacc51a15509d,
		},
		d2T: fieldElem{
			0x8109aa8f451b97, 0xb408494f999a9a, 0xd70d047f26d00a, 0x151e6a39a9d190,
			0xa2c8ffed00151a, 0x6d69a31e3eec63, 0xf2359f3681d729, 0x904d6bfb9a48d5,
		},
	},
	{
		yPlusX: fieldElem{
			0x4b10de041176f9, 0x6f2197c24749c9, 0x630571e1f09f05, 0x8f610994afc2ea,
			0xb3bb0e1150f885, 0xc48401d703c596, 0xf52b8bb217b50b, 0x71a5ff2652d2c6,
		},
		yMinusX: fieldElem{
			0x632f5cc063b400, 0x12bd48c3bc576f, 0xf72e95e3852722, 0x6bf2a453a82eb6,
			0xd5de1b1c09147f, 0xe62dfd222701f2, 0xd69a57d4cbef75, 0xe2c6c016b7b266,
		},
		d2T: fieldElem{
			0x2aa0d7b79c0a8d, 0x16cd233c1ab583, 0xc7fb09bb086637, 0xbd3c029cd8baa9,
			0xa3f571df4cb761, 0xf81f8864ce63f0, 0x1be43fca420340, 0xa00881aecb32b1,
		},
	},
}
