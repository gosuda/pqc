package ed448

import (
	"encoding/binary"
	"math/bits"

	"gosuda.org/pqc/internal/kernels"
	"gosuda.org/pqc/internal/subtleext"
)

// scalar represents an integer modulo the Ed448 subgroup order L in 7 uint64 little-endian limbs.
// L = 2^446 - C, where C = 0x8335dc163bb124b65129c96fde933d8d723a70aadc873d6d54a7bb0d.
type scalar [7]uint64

var (
	// L = 2^446 - C in 7 uint64 little-endian limbs.
	scalarOrderL = [7]uint64{
		0x2378c292ab5844f3,
		0x216cc2728dc58f55,
		0xc44edb49aed63690,
		0xffffffff7cca23e9,
		0xffffffffffffffff,
		0xffffffffffffffff,
		0x3fffffffffffffff,
	}
	// C = 2^446 - L in 4 uint64 little-endian limbs (< 2^224).
	scalarC = [4]uint64{
		0xdc873d6d54a7bb0d,
		0xde933d8d723a70aa,
		0x3bb124b65129c96f,
		0x000000008335dc16,
	}
)

// clearScalar overwrites a 7-limb scalar with zeros in constant time.
//
//ct:strict
//go:noinline
func clearScalar(p *scalar) {
	p[0], p[1], p[2], p[3] = 0, 0, 0, 0
	p[4], p[5], p[6] = 0, 0, 0
}

// clearWords9 overwrites a 9-limb scratch array with zeros in constant time.
//
//ct:strict
//go:noinline
func clearWords9(p *[9]uint64) {
	p[0], p[1], p[2], p[3] = 0, 0, 0, 0
	p[4], p[5], p[6], p[7], p[8] = 0, 0, 0, 0, 0
}

// clearWords13 overwrites a 13-limb scratch array with zeros in constant time.
//
//ct:strict
//go:noinline
func clearWords13(p *[13]uint64) {
	p[0], p[1], p[2], p[3] = 0, 0, 0, 0
	p[4], p[5], p[6], p[7] = 0, 0, 0, 0
	p[8], p[9], p[10], p[11], p[12] = 0, 0, 0, 0, 0
}

// clearWords15 overwrites a 15-limb scratch array with zeros in constant time.
//
//ct:strict
//go:noinline
func clearWords15(p *[15]uint64) {
	p[0], p[1], p[2], p[3] = 0, 0, 0, 0
	p[4], p[5], p[6], p[7] = 0, 0, 0, 0
	p[8], p[9], p[10], p[11] = 0, 0, 0, 0
	p[12], p[13], p[14] = 0, 0, 0
}

// scSubLOnce conditionally subtracts L if s >= L in constant time.
//
//ct:strict
//go:noinline
func scSubLOnce(s *scalar) {
	var diff scalar
	var borrow uint64
	for i := range 7 { // ct:public-loop
		diff[i], borrow = bits.Sub64(s[i], scalarOrderL[i], borrow)
	}
	// If borrow == 0, s >= L so select diff; else keep s.
	mask := uint64(0) - (1 ^ borrow)
	inv := ^mask
	for i := range 7 { // ct:public-loop
		s[i] = (diff[i] & mask) | (s[i] & inv)
	}
	clearScalar(&diff)
}

// scReduceWords reduces a 15-limb (<= 960-bit) unsigned integer modulo L in constant time.
// Uses 2^446 == C (mod L) three times so the result is < 2*L, then conditionally subtracts L twice.
//
//ct:strict
//go:noinline
func scReduceWords(dst *scalar, w *[15]uint64) {
	var hi1 [9]uint64
	for i := range 8 { // ct:public-loop
		hi1[i] = (w[6+i] >> 62) | (w[7+i] << 2)
	}
	hi1[8] = w[14] >> 62
	var x1 [13]uint64
	x1[0], x1[1], x1[2], x1[3], x1[4], x1[5] = w[0], w[1], w[2], w[3], w[4], w[5]
	x1[6] = w[6] & ((1 << 62) - 1)
	scMacC13(&x1, &hi1)

	var hi2 [9]uint64
	for i := range 6 { // ct:public-loop
		hi2[i] = (x1[6+i] >> 62) | (x1[7+i] << 2)
	}
	hi2[6] = x1[12] >> 62
	var x2 [13]uint64
	x2[0], x2[1], x2[2], x2[3], x2[4], x2[5] = x1[0], x1[1], x1[2], x1[3], x1[4], x1[5]
	x2[6] = x1[6] & ((1 << 62) - 1)
	scMacC13(&x2, &hi2)

	var hi3 [9]uint64
	hi3[0] = (x2[6] >> 62) | (x2[7] << 2)
	hi3[1] = (x2[7] >> 62) | (x2[8] << 2)
	var x3 [13]uint64
	x3[0], x3[1], x3[2], x3[3], x3[4], x3[5] = x2[0], x2[1], x2[2], x2[3], x2[4], x2[5]
	x3[6] = x2[6] & ((1 << 62) - 1)
	scMacC13(&x3, &hi3)

	// Final tiny fold of bits >= 446 (at most 1 bit, so result < 2^446 + C < 2*L).
	top := (x3[6] >> 62) | (x3[7] << 2)
	x3[6] &= (1 << 62) - 1
	var carry uint64
	for j := range 4 { // ct:public-loop
		hi, lo := bits.Mul64(top, scalarC[j])
		var k1, k2 uint64
		x3[j], k1 = bits.Add64(x3[j], lo, 0)
		x3[j], k2 = bits.Add64(x3[j], carry, 0)
		carry = hi + k1 + k2
	}
	for j := 4; j < 7; j++ { // ct:public-loop
		x3[j], carry = bits.Add64(x3[j], carry, 0)
	}
	dst[0], dst[1], dst[2], dst[3], dst[4], dst[5], dst[6] = x3[0], x3[1], x3[2], x3[3], x3[4], x3[5], x3[6]
	scSubLOnce(dst)
	scSubLOnce(dst)
	clearWords9(&hi1)
	clearWords9(&hi2)
	clearWords9(&hi3)
	clearWords13(&x1)
	clearWords13(&x2)
	clearWords13(&x3)
}

//ct:strict
//go:noinline
func scMacC13(dst *[13]uint64, hi *[9]uint64) {
	for i := range 9 { // ct:public-loop
		v := hi[i]
		var carry uint64
		for j := range 4 { // ct:public-loop
			pHi, pLo := bits.Mul64(v, scalarC[j])
			var k1, k2 uint64
			dst[i+j], k1 = bits.Add64(dst[i+j], pLo, 0)
			dst[i+j], k2 = bits.Add64(dst[i+j], carry, 0)
			carry = pHi + k1 + k2
		}
		for k := range 13 { // ct:public-loop
			mask := uint64(0) - ((uint64(i&15) + 3 - uint64(k&15)) >> 63)
			var nextCarry uint64
			dst[k], nextCarry = bits.Add64(dst[k], carry&mask, 0)
			carry = (nextCarry & mask) | (carry &^ mask)
		}
	}
}

// scReduce114 reduces a 114-byte little-endian integer modulo L in constant time.
//
//ct:strict
//go:noinline
func scReduce114(dst *scalar, src *[114]byte) {
	var w [15]uint64
	for i := range 14 { // ct:public-loop
		off := i * 8
		w[i] = binary.LittleEndian.Uint64(src[off : off+8])
	}
	w[14] = uint64(src[112]) | (uint64(src[113]) << 8)
	scReduceWords(dst, &w)
	clearWords15(&w)
}

// scFrom57Clamped reduces a 57-byte clamped Ed448 private scalar modulo L.
//
//ct:strict
//go:noinline
func scFrom57(dst *scalar, src *[57]byte) {
	var w [15]uint64
	for i := range 7 { // ct:public-loop
		off := i * 8
		w[i] = binary.LittleEndian.Uint64(src[off : off+8])
	}
	w[7] = uint64(src[56])
	scReduceWords(dst, &w)
	clearWords15(&w)
}

// scMulAdd sets dst = (a * b + c) mod L in constant time.
//
//ct:strict
//go:noinline
func scMulAdd(dst, a, b, c *scalar) {
	var prod [15]uint64
	prod[0], prod[1], prod[2], prod[3], prod[4], prod[5], prod[6] = c[0], c[1], c[2], c[3], c[4], c[5], c[6]
	for i := range 7 { // ct:public-loop
		ai := a[i]
		var carry uint64
		for j := range 7 { // ct:public-loop
			pHi, pLo := bits.Mul64(ai, b[j])
			var c1, c2 uint64
			sum, c1 := bits.Add64(prod[i+j], pLo, 0)
			prod[i+j], c2 = bits.Add64(sum, carry, 0)
			carry = pHi + c1 + c2
		}
		scPropCarry15(&prod, uint64(i&15)+6, carry)
	}
	scReduceWords(dst, &prod)
	clearWords15(&prod)
}

//ct:strict
//go:noinline
func scPropCarry15(prod *[15]uint64, start uint64, carry uint64) {
	for k := range 15 { // ct:public-loop
		mask := uint64(0) - ((start - uint64(k&15)) >> 63)
		var next uint64
		prod[k], next = bits.Add64(prod[k], carry&mask, 0)
		carry = (next & mask) | (carry &^ mask)
	}
}

// scToBytes encodes a canonical scalar (< L) into 57 little-endian bytes (top byte 0).
//
//ct:strict
//go:noinline
func scToBytes(out *[57]byte, s *scalar) {
	for i := range 7 { // ct:public-loop
		off := i * 8
		binary.LittleEndian.PutUint64(out[off:off+8], s[i])
	}
	out[56] = 0
}

// scFromCanonicalBytes decodes a 57-byte little-endian scalar and returns 1 iff value < L.
//
//ct:strict
//go:noinline
func scFromCanonicalBytes(dst *scalar, src *[57]byte) uint8 {
	for i := range 7 { // ct:public-loop
		off := i * 8
		dst[i] = binary.LittleEndian.Uint64(src[off : off+8])
	}
	var borrow uint64
	for i := range 7 { // ct:public-loop
		_, borrow = bits.Sub64(dst[i], scalarOrderL[i], borrow)
	}
	// Canonical iff src[56] == 0 AND borrow == 1 (dst < L).
	topZero := uint8(1 ^ ((src[56] | (^src[56] + 1)) >> 7))
	return topZero & uint8(borrow)
}

// scNibble returns the 4-bit nibble at index w (0..111) of s in constant time.
func scNibble(s *scalar, w int) uint8 {
	word, shift, ok := ed448WindowNibblePos(w)
	if !ok || word < 0 || word >= ed448ScalarLimbs || shift < 0 || shift > 60 {
		return 0
	}
	return uint8((s[word] >> uint8(shift)) & 0x0F)
}

// scIsZero returns 1 if all 7 limbs of s are zero and 0 otherwise in constant time.
//
//ct:strict
//go:noinline
func scIsZero(s *scalar) uint8 {
	var acc uint64
	for i := range 7 { // ct:public-loop
		acc |= s[i]
	}
	nonZero := (acc | (^acc + 1)) >> 63
	return uint8((1 ^ nonZero) & 1)
}

// scReduce7 reduces a 7-limb (448-bit) unsigned integer modulo L in constant time.
// Uses 2^446 == C (mod L) once so the result is < 2*L, then conditionally subtracts L once.
//
//ct:strict
//go:noinline
func scReduce7(dst, src *scalar) {
	var t scalar
	t[0], t[1], t[2], t[3], t[4], t[5] = src[0], src[1], src[2], src[3], src[4], src[5]
	t[6] = src[6] & ((1 << 62) - 1)
	top := src[6] >> 62
	var carry uint64
	for j := range 4 { // ct:public-loop
		hi, lo := bits.Mul64(top, scalarC[j])
		var k1, k2 uint64
		t[j], k1 = bits.Add64(t[j], lo, 0)
		t[j], k2 = bits.Add64(t[j], carry, 0)
		carry = hi + k1 + k2
	}
	for j := 4; j < 7; j++ { // ct:public-loop
		t[j], carry = bits.Add64(t[j], carry, 0)
	}
	scSubLOnce(&t)
	for i := range 7 { // ct:public-loop
		dst[i] = t[i]
	}
	clearScalar(&t)
}

// scDiv2ModL replaces canonical s (< L) with s * 2^-1 mod L in constant time.
//
//ct:strict
//go:noinline
func scDiv2ModL(s *scalar) {
	mask := uint64(0) - (s[0] & 1)
	var carry uint64
	for i := range 7 { // ct:public-loop
		s[i], carry = bits.Add64(s[i], scalarOrderL[i]&mask, carry)
	}
	for i := range 6 { // ct:public-loop
		s[i] = (s[i] >> 1) | (s[i+1] << 63)
	}
	s[6] = (s[6] >> 1) | (carry << 63)
}

// scDiv4ModL sets dst = src * 4^-1 mod L for canonical src (< L) in constant time.
//
//ct:strict
//go:noinline
func scDiv4ModL(dst, src *scalar) {
	for i := range 7 { // ct:public-loop
		dst[i] = src[i]
	}
	scDiv2ModL(dst)
	scDiv2ModL(dst)
}

// scSubFromL sets dst = L - src for canonical src in [0, L-1] in constant time.
// Note that src == 0 produces L, which is odd and strictly < 2^446.
//
//ct:strict
//go:noinline
func scSubFromL(dst, src *scalar) {
	var borrow uint64
	for i := range 7 { // ct:public-loop
		dst[i], borrow = bits.Sub64(scalarOrderL[i], src[i], borrow)
	}
}

// scCMov sets dst = src if cond != 0, leaving dst unchanged if cond == 0, in constant time.
//
//ct:strict
//go:noinline
func scCMov(dst, src *scalar, cond uint8) {
	c := uint64(subtleext.IsNonZeroU32(uint32(cond)))
	for i := range 7 { // ct:public-loop
		dst[i] = kernels.Ed448FeCMovLimb(dst[i], src[i], c)
	}
}

// scFromClampedX448Div4 decodes a clamped 56-byte X448 scalar (multiple of 4) and
// divides it by 4 into a 7-limb scalar (< 2^446) in constant time.
//
//ct:strict
//go:noinline
func scFromClampedX448Div4(dst *scalar, k *[56]byte) {
	var w scalar
	for i := range 7 { // ct:public-loop
		off := i * 8
		w[i] = binary.LittleEndian.Uint64(k[off : off+8])
	}
	for i := range 6 { // ct:public-loop
		dst[i] = (w[i] >> 2) | (w[i+1] << 62)
	}
	dst[6] = w[6] >> 2
	clearScalar(&w)
}
