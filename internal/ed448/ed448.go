// Package ed448 implements RFC 8032 Ed448 signatures over Edwards448
// (Goldilocks prime p = 2^448 - 2^224 - 1) in pure constant-time Go.
package ed448

import (
	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/keccak"
	"gosuda.org/pqc/internal/kernels"
	"gosuda.org/pqc/internal/subtleext"
)

const (
	// ed448DNeg is -d = 39081 for the untwisted Edwards curve x^2 + y^2 = 1 - 39081*x^2*y^2.
	ed448DNeg uint64 = 39081
)

var dom4Prefix = [8]byte{'S', 'i', 'g', 'E', 'd', '4', '4', '8'}

// projPoint represents a projective point (X:Y:Z) on x^2 + y^2 = 1 - 39081*x^2*y^2.
type projPoint struct {
	x fieldElem
	y fieldElem
	z fieldElem
}

//ct:strict
//go:noinline
func pointIdentity(p *projPoint) {
	feZero(&p.x)
	feOne(&p.y)
	feOne(&p.z)
}

// pointCMov sets dst = src if cond != 0 in constant time.
//
//ct:strict
//go:noinline
func pointCMov(dst, src *projPoint, cond uint8) {
	feCMov(&dst.x, &src.x, cond)
	feCMov(&dst.y, &src.y, cond)
	feCMov(&dst.z, &src.z, cond)
}

// pointDouble computes dst = 2*p using RFC 8032 Section 5.2.4 complete doubling formulas.
func pointDouble(dst, p *projPoint) {
	var xPlusY, b, c, d, e, h, j, bMinusE, cMinusD fieldElem
	feAdd(&xPlusY, &p.x, &p.y)
	feSqr(&b, &xPlusY)
	feSqr(&c, &p.x)
	feSqr(&d, &p.y)
	feAdd(&e, &c, &d)
	feSqr(&h, &p.z)
	feAdd(&j, &h, &h)
	feSub(&j, &e, &j)
	feSub(&bMinusE, &b, &e)
	feSub(&cMinusD, &c, &d)
	feMul(&dst.x, &bMinusE, &j)
	feMul(&dst.y, &e, &cMinusD)
	feMul(&dst.z, &e, &j)
}

// pointAdd computes dst = p + q using RFC 8032 Section 5.2.4 complete addition formulas
// for a = +1, d = -39081.
func pointAdd(dst, p, q *projPoint) {
	var a, b, c, d, cd, e, f, g, pXY, qXY, h, t1, t2, af, ag fieldElem
	feMul(&a, &p.z, &q.z)
	feSqr(&b, &a)
	feMul(&c, &p.x, &q.x)
	feMul(&d, &p.y, &q.y)
	feMul(&cd, &c, &d)
	// E = d * C * D = (-39081) * C * D, so F = B - E = B + 39081*CD and G = B + E = B - 39081*CD.
	feMulSmall(&e, &cd, ed448DNeg)
	feAdd(&f, &b, &e)
	feSub(&g, &b, &e)
	feAdd(&pXY, &p.x, &p.y)
	feAdd(&qXY, &q.x, &q.y)
	feMul(&h, &pXY, &qXY)
	feSub(&t1, &h, &c)
	feSub(&t1, &t1, &d)
	feSub(&t2, &d, &c)
	feMul(&af, &a, &f)
	feMul(&ag, &a, &g)
	feMul(&dst.x, &af, &t1)
	feMul(&dst.y, &ag, &t2)
	feMul(&dst.z, &f, &g)
}

//ct:strict
//go:noinline
func clearProjPoint(p *projPoint) {
	for i := range 8 { // ct:public-loop
		p.x[i] = 0
		p.y[i] = 0
		p.z[i] = 0
	}
}

// ed448WindowLookup selects tbl[nib] into out in constant time (tbl[0] is the identity point).
//
//ct:strict
//go:noinline
func ed448WindowLookup(out *projPoint, tbl *[16]projPoint, nib uint8) {
	pointIdentity(out)
	for idx := uint8(1); idx < 16; idx++ { // ct:public-loop
		eq := uint8(kernels.Ed448WindowSelectMask(nib, idx) & 1)
		pointCMov(out, &tbl[idx], eq)
	}
}

// pointScalarMult computes dst = [s]p in constant time using a 4-bit fixed window
// with constant-time table selection over 16 projective points.
func pointScalarMult(dst, p *projPoint, s *scalar) {
	var table [16]projPoint
	pointIdentity(&table[0])
	table[1] = *p
	for i := 2; i < 16; i++ { // ct:public-loop
		pointAdd(&table[i], &table[i-1], p)
	}
	var acc, selected projPoint
	pointIdentity(&acc)
	// Process 112 4-bit windows from most-significant nibble (bit 444..447) down to 0.
	sched := initEd448WindowSchedule()
	for !ed448WindowFinished(sched) { // ct:public-loop
		nextSched, w, ok := stepEd448WindowSchedule(sched)
		if !ok {
			break
		}
		sched = nextSched
		pointDouble(&acc, &acc)
		pointDouble(&acc, &acc)
		pointDouble(&acc, &acc)
		pointDouble(&acc, &acc)
		nib := scNibble(s, w)
		ed448WindowLookup(&selected, &table, nib)
		pointAdd(&acc, &acc, &selected)
	}
	*dst = acc
	for i := range table {
		clearProjPoint(&table[i])
	}
	clearProjPoint(&acc)
	clearProjPoint(&selected)
}

func pointEncode(out *[PublicKeySize]byte, p *projPoint) {
	var zInv, x, y fieldElem
	feInv(&zInv, &p.z)
	feMul(&x, &p.x, &zInv)
	feMul(&y, &p.y, &zInv)
	var xBytes, yBytes [56]byte
	feToBytes(&xBytes, &x)
	feToBytes(&yBytes, &y)
	copy(out[:56], yBytes[:])
	out[56] = (xBytes[0] & 1) << 7
}

func pointDecode(dst *projPoint, enc *[PublicKeySize]byte) bool {
	xSign, okTop := ed448CheckPointTopByte(enc[56])
	if !okTop {
		return false
	}
	var yBytes [56]byte
	copy(yBytes[:], enc[:56])
	var y fieldElem
	if feFromBytesStrict(&y, &yBytes) == 0 || !ed448CheckCanonicalLimbs((*[ed448Limbs]uint64)(&y)) {
		return false
	}
	// Recover x from x^2 = (y^2 - 1) / (d*y^2 - 1) = (1 - y^2) / (1 + 39081*y^2).
	var one, y2, u, dy2, v, u2, u3, u5, v2, v3, u3v, u5v3, x, check, x2, negX fieldElem
	feOne(&one)
	feSqr(&y2, &y)
	feSub(&u, &one, &y2)
	feMulSmall(&dy2, &y2, ed448DNeg)
	feAdd(&v, &one, &dy2)

	// Compute x = (u^3 * v) * (u^5 * v^3)^((p-3)/4) mod p.
	feSqr(&u2, &u)
	feMul(&u3, &u2, &u)
	feMul(&u5, &u3, &u2)
	feSqr(&v2, &v)
	feMul(&v3, &v2, &v)
	feMul(&u3v, &u3, &v)
	feMul(&u5v3, &u5, &v3)
	fePowPMinus3Div4(&x, &u5v3)
	feMul(&x, &x, &u3v)

	feSqr(&x2, &x)
	feMul(&check, &x2, &v)
	if feEqual(&check, &u) == 0 {
		return false
	}
	if !ed448DecodeXSignValid(feIsZero(&x) == 1, xSign) {
		return false
	}
	var xBytes [56]byte
	feToBytes(&xBytes, &x)
	feNeg(&negX, &x)
	feCMov(&x, &negX, (xBytes[0]&1)^xSign)

	dst.x = x
	dst.y = y
	feOne(&dst.z)
	return true
}

func pointEqual(a, b *projPoint) bool {
	var lhsX, rhsX, lhsY, rhsY fieldElem
	feMul(&lhsX, &a.x, &b.z)
	feMul(&rhsX, &b.x, &a.z)
	feMul(&lhsY, &a.y, &b.z)
	feMul(&rhsY, &b.y, &a.z)
	return (feEqual(&lhsX, &rhsX) & feEqual(&lhsY, &rhsY)) == 1
}

// pointIsSmallOrder reports whether [4]p equals the identity point (0 : 1 : 1),
// which holds iff p lies in the 4-torsion subgroup.
func pointIsSmallOrder(p *projPoint) bool {
	var d2, d4 projPoint
	pointDouble(&d2, p)
	pointDouble(&d4, &d2)
	return (feIsZero(&d4.x) & feEqual(&d4.y, &d4.z)) == 1
}

func writeDom4(xof *keccak.Sponge, phFlag byte, ctx []byte) {
	if !validEd448ContextLen(len(ctx)) || !validEd448PHFlag(phFlag) {
		return
	}
	xof.Write(dom4Prefix[:])
	var hdr [2]byte
	hdr[0] = phFlag
	hdr[1] = byte(len(ctx) & 0xFF)
	xof.Write(hdr[:])
	xof.Write(ctx)
}

func ed448BaseMult(dst *projPoint, k *scalar) {
	if _, _, ok := ed448ValidCombGeometry(combV, combW, combE, combTableSize); !ok {
		return
	}
	scalarBaseMultComb(dst, k)
}

func clampEd448Scalar(s *[57]byte) {
	clampEd448ScalarVerified(s)
}

// ValidatePublicKey reports whether pk is a canonical RFC 8032 Edwards448 point
// outside the 4-torsion subgroup.
func ValidatePublicKey(pk *[PublicKeySize]byte) bool {
	var aPt projPoint
	decoded := pointDecode(&aPt, pk)
	if !decoded {
		return ed448PointAccepted(false, false)
	}
	return ed448PointAccepted(true, pointIsSmallOrder(&aPt))
}

// NewKeyFromSeed derives a 114-byte Ed448 private key (seed || pub) from a 57-byte seed.
func NewKeyFromSeed(seed *[SeedSize]byte, dst *[PrivateKeySize]byte) {
	if !validEd448KeySigLens(len(seed), PublicKeySize, len(dst), SignatureSize) {
		return
	}
	var h [114]byte
	xof := keccak.NewSHAKE256()
	xof.Write(seed[:])
	xof.Read(h[:])
	xof.Zeroize()

	var clamped [57]byte
	copy(clamped[:], h[:57])
	clampEd448Scalar(&clamped)
	var s scalar
	scFrom57(&s, &clamped)

	var pubPt projPoint
	ed448BaseMult(&pubPt, &s)

	var pub [PublicKeySize]byte
	pointEncode(&pub, &pubPt)

	ed448JoinPair57(dst, seed, &pub)

	subtleext.ClearBytes(h[:])
	subtleext.ClearBytes(clamped[:])
	subtleext.ClearU64(s[:])
	clearProjPoint(&pubPt)
}

func hashDom4Scalar(dst *scalar, phFlag byte, ctx []byte, parts ...[]byte) {
	var digest [114]byte
	xof := keccak.NewSHAKE256()
	writeDom4(&xof, phFlag, ctx)
	for _, p := range parts {
		if len(p) > 0 {
			xof.Write(p)
		}
	}
	xof.Read(digest[:])
	xof.Zeroize()
	scReduce114(dst, &digest)
	subtleext.ClearBytes(digest[:])
}

type ed448Input struct {
	msg    []byte
	ctx    []byte
	phFlag byte
}

func signWithPH(sk *[PrivateKeySize]byte, in ed448Input, sig *[SignatureSize]byte) error {
	if !validEd448ContextLen(len(in.ctx)) || !validEd448PHFlag(in.phFlag) {
		return pqc.ErrInvalidInput
	}
	var h [114]byte
	xof := keccak.NewSHAKE256()
	xof.Write(sk[:SeedSize])
	xof.Read(h[:])
	xof.Zeroize()

	var clamped [57]byte
	copy(clamped[:], h[:57])
	clampEd448Scalar(&clamped)
	var s scalar
	scFrom57(&s, &clamped)

	var r scalar
	hashDom4Scalar(&r, in.phFlag, in.ctx, h[57:], in.msg)

	var rPt projPoint
	ed448BaseMult(&rPt, &r)
	var rEnc [PublicKeySize]byte
	pointEncode(&rEnc, &rPt)

	var k, bigS scalar
	hashDom4Scalar(&k, in.phFlag, in.ctx, rEnc[:], sk[SeedSize:], in.msg)
	scMulAdd(&bigS, &k, &s, &r)

	var sEnc [57]byte
	scToBytes(&sEnc, &bigS)
	ed448JoinPair57(sig, &rEnc, &sEnc)

	subtleext.ClearBytes(h[:])
	subtleext.ClearBytes(clamped[:])
	subtleext.ClearU64(s[:])
	subtleext.ClearU64(r[:])
	subtleext.ClearU64(bigS[:])
	clearProjPoint(&rPt)
	return nil
}

// Sign signs msg with the 114-byte Ed448 private key and optional RFC 8032 context (len <= 255).
func Sign(sk *[PrivateKeySize]byte, msg, ctx []byte, sig *[SignatureSize]byte) error {
	return signWithPH(sk, ed448Input{msg: msg, ctx: ctx, phFlag: 0}, sig)
}

// SignPreHash signs a 64-byte SHAKE256 pre-hash digest under RFC 8032 Ed448ph (phflag=1)
// with an optional context (len <= 255).
func SignPreHash(sk *[PrivateKeySize]byte, phDigest *[64]byte, ctx []byte, sig *[SignatureSize]byte) error {
	return signWithPH(sk, ed448Input{msg: phDigest[:], ctx: ctx, phFlag: 1}, sig)
}

func verifyWithPH(pk *[PublicKeySize]byte, in ed448Input, sig *[SignatureSize]byte) bool {
	if !validEd448ContextLen(len(in.ctx)) || !validEd448PHFlag(in.phFlag) {
		return false
	}
	var aPt, rPt projPoint
	aDecoded := pointDecode(&aPt, pk)
	aSmall := aDecoded && pointIsSmallOrder(&aPt)
	if !ed448PointAccepted(aDecoded, aSmall) {
		return false
	}
	var rEnc, sEnc [PublicKeySize]byte
	ed448SplitSigParts(sig, &rEnc, &sEnc)
	rDecoded := pointDecode(&rPt, &rEnc)
	rSmall := rDecoded && pointIsSmallOrder(&rPt)
	var bigS scalar
	sCanon := scFromCanonicalBytes(&bigS, &sEnc) == 1
	gate := ed448VerifyGate{
		ctxLen:      int32(len(in.ctx)), //nolint:gosec // validated <= 255 above
		phFlag:      in.phFlag,
		aDecoded:    aDecoded,
		aSmallOrder: aSmall,
		rDecoded:    rDecoded,
		rSmallOrder: rSmall,
		sCanonical:  sCanon,
	}
	if !ed448VerifyGateAccepted(gate) {
		return false
	}
	var kHash [114]byte
	kXof := keccak.NewSHAKE256()
	writeDom4(&kXof, in.phFlag, in.ctx)
	kXof.Write(rEnc[:])
	kXof.Write(pk[:])
	kXof.Write(in.msg)
	kXof.Read(kHash[:])
	kXof.Zeroize()

	var k scalar
	scReduce114(&k, &kHash)

	var lhs, kA, rhs projPoint
	ed448BaseMult(&lhs, &bigS)
	pointScalarMult(&kA, &aPt, &k)
	pointAdd(&rhs, &rPt, &kA)
	return pointEqual(&lhs, &rhs)
}

// Verify strictly verifies an Ed448 signature under RFC 8032 (rejecting non-canonical
// R, A, S and enforcing cofactorless [S]B == R + [k]A for SUF-CMA).
func Verify(pk *[PublicKeySize]byte, msg, ctx []byte, sig *[SignatureSize]byte) bool {
	return verifyWithPH(pk, ed448Input{msg: msg, ctx: ctx, phFlag: 0}, sig)
}

// VerifyPreHash strictly verifies an RFC 8032 Ed448ph signature over a 64-byte SHAKE256
// pre-hash digest (phflag=1).
func VerifyPreHash(pk *[PublicKeySize]byte, phDigest *[64]byte, ctx []byte, sig *[SignatureSize]byte) bool {
	return verifyWithPH(pk, ed448Input{msg: phDigest[:], ctx: ctx, phFlag: 1}, sig)
}
