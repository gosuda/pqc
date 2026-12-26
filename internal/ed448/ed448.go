// Package ed448 implements RFC 8032 Ed448 signatures over Edwards448
// (Goldilocks prime p = 2^448 - 2^224 - 1) in pure constant-time Go.
package ed448

import (
	"gosuda.org/pqc/internal/keccak"
	"gosuda.org/pqc/internal/subtleext"
)

const (
	// SeedSize is the length in bytes of an Ed448 private key seed.
	SeedSize = 57
	// PublicKeySize is the length in bytes of an Ed448 public key.
	PublicKeySize = 57
	// PrivateKeySize is the length in bytes of an expanded Ed448 private key (seed || pub).
	PrivateKeySize = 114
	// SignatureSize is the length in bytes of an Ed448 signature (R || S).
	SignatureSize = 114

	// ed448DNeg is -d = 39081 for the untwisted Edwards curve x^2 + y^2 = 1 - 39081*x^2*y^2.
	ed448DNeg uint64 = 39081
)

var (
	basePointX = fieldElem{
		0x26a82bc70cc05e, 0x80e18b00938e26, 0xf72ab66511433b, 0xa3d3a46412ae1a,
		0x0f1767ea6de324, 0x36da9e14657047, 0xed221d15a622bf, 0x4f1970c66bed0d,
	}
	basePointY = fieldElem{
		0x08795bf230fa14, 0x132c4ed7c8ad98, 0x1ce67c39c4fdbd, 0x05a0c2d73ad3ff,
		0xa3984087789c1e, 0xc7624bea73736c, 0x248876203756c9, 0x693f46716eb6bc,
	}
	dom4Prefix = [8]byte{'S', 'i', 'g', 'E', 'd', '4', '4', '8'}
)

// projPoint represents a projective point (X:Y:Z) on x^2 + y^2 = 1 - 39081*x^2*y^2.
type projPoint struct {
	x fieldElem
	y fieldElem
	z fieldElem
}

func pointIdentity(p *projPoint) {
	feZero(&p.x)
	feOne(&p.y)
	feOne(&p.z)
}

func pointBase(p *projPoint) {
	p.x = basePointX
	p.y = basePointY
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

func clearProjPoint(p *projPoint) {
	subtleext.ClearU64(p.x[:])
	subtleext.ClearU64(p.y[:])
	subtleext.ClearU64(p.z[:])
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
	for w := 111; w >= 0; w-- { // ct:public-loop
		pointDouble(&acc, &acc)
		pointDouble(&acc, &acc)
		pointDouble(&acc, &acc)
		pointDouble(&acc, &acc)
		nib := scNibble(s, w)
		pointIdentity(&selected)
		for idx := 1; idx < 16; idx++ { // ct:public-loop
			eq := subtleext.IsZeroU8(nib ^ uint8(idx))
			pointCMov(&selected, &table[idx], eq)
		}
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
	if enc[56]&0x7F != 0 {
		return false
	}
	xSign := enc[56] >> 7
	var yBytes [56]byte
	copy(yBytes[:], enc[:56])
	var y fieldElem
	if feFromBytesStrict(&y, &yBytes) == 0 {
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
	if feIsZero(&x) == 1 && xSign == 1 {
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

func writeDom4(xof *keccak.Sponge, ctx []byte) {
	xof.Write(dom4Prefix[:])
	var hdr [2]byte
	hdr[0] = 0
	hdr[1] = byte(len(ctx) & 0xFF)
	xof.Write(hdr[:])
	xof.Write(ctx)
}

func clampEd448Scalar(s *[57]byte) {
	s[0] &= 0xFC
	s[55] |= 0x80
	s[56] = 0x00
}

// NewKeyFromSeed derives a 114-byte Ed448 private key (seed || pub) from a 57-byte seed.
func NewKeyFromSeed(seed *[SeedSize]byte, dst *[PrivateKeySize]byte) {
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

	var base, pubPt projPoint
	pointBase(&base)
	pointScalarMult(&pubPt, &base, &s)

	var pub [PublicKeySize]byte
	pointEncode(&pub, &pubPt)

	copy(dst[:SeedSize], seed[:])
	copy(dst[SeedSize:], pub[:])

	subtleext.ClearBytes(h[:])
	subtleext.ClearBytes(clamped[:])
	subtleext.ClearU64(s[:])
}

func hashDom4Scalar(dst *scalar, ctx []byte, parts ...[]byte) {
	var digest [114]byte
	xof := keccak.NewSHAKE256()
	writeDom4(&xof, ctx)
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

// Sign signs msg with the 114-byte Ed448 private key and optional RFC 8032 context (len <= 255).
func Sign(sk *[PrivateKeySize]byte, msg, ctx []byte, sig *[SignatureSize]byte) {
	if len(ctx) > 255 {
		panic("ed448: context length exceeds 255 bytes")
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
	hashDom4Scalar(&r, ctx, h[57:], msg)

	var base, rPt projPoint
	pointBase(&base)
	pointScalarMult(&rPt, &base, &r)
	var rEnc [PublicKeySize]byte
	pointEncode(&rEnc, &rPt)

	var k, bigS scalar
	hashDom4Scalar(&k, ctx, rEnc[:], sk[SeedSize:], msg)
	scMulAdd(&bigS, &k, &s, &r)

	var sEnc [57]byte
	scToBytes(&sEnc, &bigS)
	copy(sig[:57], rEnc[:])
	copy(sig[57:], sEnc[:])

	subtleext.ClearBytes(h[:])
	subtleext.ClearBytes(clamped[:])
	subtleext.ClearU64(s[:])
	subtleext.ClearU64(r[:])
	subtleext.ClearU64(bigS[:])
}

// Verify strictly verifies an Ed448 signature under RFC 8032 (rejecting non-canonical
// R, A, S and enforcing cofactorless [S]B == R + [k]A for SUF-CMA).
func Verify(pk *[PublicKeySize]byte, msg, ctx []byte, sig *[SignatureSize]byte) bool {
	if len(ctx) > 255 {
		return false
	}
	var aPt, rPt projPoint
	if !pointDecode(&aPt, pk) {
		return false
	}
	var rEnc [PublicKeySize]byte
	copy(rEnc[:], sig[:57])
	if !pointDecode(&rPt, &rEnc) {
		return false
	}
	var sEnc [57]byte
	copy(sEnc[:], sig[57:])
	var bigS scalar
	if scFromCanonicalBytes(&bigS, &sEnc) == 0 {
		return false
	}
	var kHash [114]byte
	kXof := keccak.NewSHAKE256()
	writeDom4(&kXof, ctx)
	kXof.Write(rEnc[:])
	kXof.Write(pk[:])
	kXof.Write(msg)
	kXof.Read(kHash[:])
	kXof.Zeroize()

	var k scalar
	scReduce114(&k, &kHash)

	var base, lhs, kA, rhs projPoint
	pointBase(&base)
	pointScalarMult(&lhs, &base, &bigS)
	pointScalarMult(&kA, &aPt, &k)
	pointAdd(&rhs, &rPt, &kA)
	return pointEqual(&lhs, &rhs)
}
