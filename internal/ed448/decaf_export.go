package ed448

import (
	"encoding/binary"

	"gosuda.org/pqc/internal/kernels"
)

// FieldElem represents an element of GF(2^448 - 2^224 - 1) in 8 radix-2^56 limbs.
type FieldElem = fieldElem

// ProjPoint represents a projective point (X:Y:Z) on untwisted Edwards448
// (x^2 + y^2 = 1 - 39081*x^2*y^2).
type ProjPoint = projPoint

// Scalar represents an integer modulo the Ed448/decaf448 prime subgroup order L
// in 7 uint64 little-endian limbs.
type Scalar = scalar

// FeZero sets dst = 0 in GF(p).
//
//ct:strict
//go:noinline
func FeZero(dst *FieldElem) {
	feZero(dst)
}

// FeOne sets dst = 1 in GF(p).
//
//ct:strict
//go:noinline
func FeOne(dst *FieldElem) {
	feOne(dst)
}

// FeAdd sets dst = a + b mod p with output limbs strictly < 2^56.
//
//ct:strict
//go:noinline
func FeAdd(dst, a, b *FieldElem) {
	feAdd(dst, a, b)
}

// FeSub sets dst = a - b mod p with output limbs strictly < 2^56.
//
//ct:strict
//go:noinline
func FeSub(dst, a, b *FieldElem) {
	feSub(dst, a, b)
}

// FeNeg sets dst = -a mod p with output limbs strictly < 2^56.
//
//ct:strict
//go:noinline
func FeNeg(dst, a *FieldElem) {
	feNeg(dst, a)
}

// FeMul sets dst = a * b mod p with output limbs strictly < 2^56.
//
//ct:strict
//go:noinline
func FeMul(dst, a, b *FieldElem) {
	kernels.X448FeMul((*[8]uint64)(dst), (*[8]uint64)(a), (*[8]uint64)(b))
}

// FeMulSmall sets dst = a * c mod p where c < 2^20.
//
//ct:strict
//go:noinline
func FeMulSmall(dst, a *FieldElem, c uint64) {
	feMulSmall(dst, a, c)
}

// FeSqr sets dst = a^2 mod p with output limbs strictly < 2^56.
//
//ct:strict
//go:noinline
func FeSqr(dst, a *FieldElem) {
	kernels.X448FeSqr((*[8]uint64)(dst), (*[8]uint64)(a))
}

// FeCMov sets dst = src if cond != 0, leaving dst unchanged if cond == 0, in constant time.
//
//ct:strict
//go:noinline
func FeCMov(dst, src *FieldElem, cond uint8) {
	feCMov(dst, src, cond)
}

// FeEqual returns 1 if a == b (mod p) and 0 otherwise in constant time.
//
//ct:strict
//go:noinline
func FeEqual(a, b *FieldElem) uint8 {
	return feEqual(a, b)
}

// FeIsZero returns 1 if a == 0 (mod p) and 0 otherwise in constant time.
//
//ct:strict
//go:noinline
func FeIsZero(a *FieldElem) uint8 {
	return feIsZero(a)
}

// FeCanonicalize reduces dst into [0, p-1] in constant time.
//
//ct:strict
//go:noinline
func FeCanonicalize(dst *FieldElem) {
	feCanonicalize(dst)
}

// FeFromBytesStrict decodes 56 little-endian bytes into dst and returns 1 if the
// input is strictly canonical (< p) and 0 otherwise, in constant time.
//
//ct:strict
//go:noinline
func FeFromBytesStrict(dst *FieldElem, src *[56]byte) uint8 {
	return feFromBytesStrict(dst, src)
}

// FeToBytes encodes a field element canonically into 56 little-endian bytes.
//
//ct:strict
//go:noinline
func FeToBytes(out *[56]byte, a *FieldElem) {
	feToBytes(out, a)
}

// ClearFieldElem overwrites a field element with zeros in constant time.
//
//ct:strict
//go:noinline
func ClearFieldElem(p *FieldElem) {
	clearFieldElem(p)
}

// FeIsNegative reports whether the canonical representative of a modulo
// p = 2^448 - 2^224 - 1 is odd (RFC 9496 IS_NEGATIVE(x) = (x mod p) mod 2),
// returning 1 if negative (odd) and 0 if non-negative (even) in constant time.
//
//ct:strict
//go:noinline
func FeIsNegative(a *FieldElem) uint8 {
	t := *a
	feCanonicalize(&t)
	neg := uint8(t[0] & 1)
	clearFieldElem(&t)
	return neg
}

// FeInvSqrtSelect completes the constant-time check and canonical non-negative sign
// selection stage of RFC 9496 Section 5.2 SQRT_RATIO_M1(u, v) given a candidate
// root r and check = v * r^2. Returns 1 iff check == u (mod p).
//
//ct:strict
//go:noinline
func FeInvSqrtSelect(out, r, check, u *FieldElem) uint8 {
	wasSquare := feEqual(check, u)
	t := *r
	neg := FeIsNegative(&t)
	var negT fieldElem
	feNeg(&negT, &t)
	feCMov(&t, &negT, neg)
	feCanonicalize(&t)
	*out = t
	clearFieldElem(&negT)
	clearFieldElem(&t)
	return wasSquare
}

// FeInvSqrt computes the RFC 9496 Section 5.2 square root of a ratio
// SQRT_RATIO_M1(u, v) in GF(p) for p = 2^448 - 2^224 - 1 (p == 3 mod 4) in constant time.
//
// If u/v is a square in GF(p) (including u == 0), FeInvSqrt writes the unique
// canonical non-negative square root sqrt(u/v) to out and returns 1.
// Otherwise (u/v is non-square, or u != 0 and v == 0), it writes the unique
// canonical non-negative sqrt(-u/v) (or 0 if v == 0) to out and returns 0.
// In particular, FeInvSqrt(out, &one, v) computes 1/sqrt(v) when v is a non-zero square.
// Safe when out aliases u or v.
//
//ct:strict
//go:noinline
func FeInvSqrt(out, u, v *FieldElem) uint8 {
	var uv, pow, r, r2, check fieldElem
	FeMul(&uv, u, v)
	fePowPMinus3Div4(&pow, &uv)
	FeMul(&r, u, &pow)
	FeSqr(&r2, &r)
	FeMul(&check, v, &r2)
	wasSquare := FeInvSqrtSelect(out, &r, &check, u)
	clearFieldElem4(&uv, &pow, &r, &r2)
	clearFieldElem(&check)
	return wasSquare
}

// NewProjPoint returns a projective point initialized to (x : y : z).
func NewProjPoint(x, y, z FieldElem) ProjPoint {
	return ProjPoint{x: x, y: y, z: z}
}

// SetProjPoint writes projective coordinates (x : y : z) into dst in constant time.
//
//ct:strict
//go:noinline
func SetProjPoint(dst *ProjPoint, x, y, z *FieldElem) {
	for i := range 8 { // ct:public-loop
		dst.x[i] = x[i]
		dst.y[i] = y[i]
		dst.z[i] = z[i]
	}
}

// Coords returns pointers to the projective coordinates (X, Y, Z) of p.
//
//ct:strict
//go:noinline
func (p *projPoint) Coords() (x, y, z *FieldElem) {
	return &p.x, &p.y, &p.z
}

// PointIdentity sets p to the Edwards448 identity point (0 : 1 : 1).
//
//ct:strict
//go:noinline
func PointIdentity(p *ProjPoint) {
	pointIdentity(p)
}

// PointAdd computes dst = p + q using complete Edwards448 addition formulas.
func PointAdd(dst, p, q *ProjPoint) {
	pointAdd(dst, p, q)
}

// PointDouble computes dst = 2*p using complete Edwards448 doubling formulas.
func PointDouble(dst, p *ProjPoint) {
	pointDouble(dst, p)
}

// PointEqual reports whether projective points a and b represent the same Edwards448 point.
func PointEqual(a, b *ProjPoint) bool {
	return pointEqual(a, b)
}

// PointCMov sets dst = src if cond != 0, leaving dst unchanged if cond == 0, in constant time.
//
//ct:strict
//go:noinline
func PointCMov(dst, src *ProjPoint, cond uint8) {
	pointCMov(dst, src, cond)
}

// PointScalarMult computes dst = [s]p in constant time using a 4-bit fixed window.
func PointScalarMult(dst, p *ProjPoint, s *Scalar) {
	pointScalarMult(dst, p, s)
}

// ScalarBaseMultComb computes dst = [k]B_Ed448 in constant time using the precomputed
// MLSB-set comb table on the 4-isogenous twisted Edwards curve.
//
//ct:strict
//go:noinline
func ScalarBaseMultComb(dst *ProjPoint, k *Scalar) {
	scalarBaseMultComb(dst, k)
}

// ClearProjPoint overwrites a projective point with zeros in constant time.
//
//ct:strict
//go:noinline
func ClearProjPoint(p *ProjPoint) {
	clearProjPoint(p)
}

// ScIsZero returns 1 if all 7 limbs of s are zero and 0 otherwise in constant time.
//
//ct:strict
//go:noinline
func ScIsZero(s *Scalar) uint8 {
	return scIsZero(s)
}

// ClearScalar overwrites a 7-limb scalar with zeros in constant time.
//
//ct:strict
//go:noinline
func ClearScalar(p *Scalar) {
	clearScalar(p)
}

// ScReduceWide112 reduces a 112-byte little-endian unsigned integer modulo L in
// constant time with zero heap allocations and wipes all temporary words.
//
//ct:strict
//go:noinline
func ScReduceWide112(dst *Scalar, src *[112]byte) {
	var w [15]uint64
	for i := range 14 { // ct:public-loop
		off := i * 8
		w[i] = binary.LittleEndian.Uint64(src[off : off+8])
	}
	scReduceWords(dst, &w)
	clearWords15(&w)
}
