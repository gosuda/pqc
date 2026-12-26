package ed448

import (
	"encoding/binary"
	"math/bits"
)

const mask56 uint64 = (1 << 56) - 1

// fieldElem represents an element of GF(2^448 - 2^224 - 1) in 8 radix-2^56 limbs.
// Invariant for reduced elements: 0 <= fe[i] < 2^56 for all i in 0..7.
type fieldElem [8]uint64

// feZero returns 0 in GF(p).
func feZero(dst *fieldElem) {
	for i := range 8 { // ct:public-loop
		dst[i] = 0
	}
}

// feOne sets dst = 1 in GF(p).
func feOne(dst *fieldElem) {
	dst[0] = 1
	for i := 1; i < 8; i++ { // ct:public-loop
		dst[i] = 0
	}
}

// feCarryWeak propagates carries through 8 radix-2^56 limbs using 2^448 == 2^224 + 1 (mod p).
// Guarantees 0 <= dst[i] < 2^56 for all i in 0..7 on all feAdd/feSub/feMul inputs.
//
//ct:strict
//go:noinline
func feCarryWeak(dst *fieldElem) {
	for range 2 { // ct:public-loop
		c := dst[0] >> 56
		dst[0] &= mask56
		for i := 1; i < 8; i++ { // ct:public-loop
			v := dst[i] + c
			dst[i] = v & mask56
			c = v >> 56
		}
		dst[0] += c
		dst[4] += c
	}
	c := dst[0] >> 56
	dst[0] &= mask56
	for i := 1; i < 8; i++ { // ct:public-loop
		v := dst[i] + c
		dst[i] = v & mask56
		c = v >> 56
	}
}

// feAdd sets dst = a + b mod p with limbs strictly < 2^56.
//
//ct:strict
//go:noinline
func feAdd(dst, a, b *fieldElem) {
	for i := range 8 { // ct:public-loop
		dst[i] = a[i] + b[i]
	}
	feCarryWeak(dst)
}

// feSub sets dst = a - b mod p with limbs strictly < 2^56.
// Adds 2*p to keep every limb strictly non-negative before carry propagation.
//
//ct:strict
//go:noinline
func feSub(dst, a, b *fieldElem) {
	const twoP = 2 * mask56
	const twoP4 = 2 * (mask56 - 1)
	dst[0] = a[0] + twoP - b[0]
	dst[1] = a[1] + twoP - b[1]
	dst[2] = a[2] + twoP - b[2]
	dst[3] = a[3] + twoP - b[3]
	dst[4] = a[4] + twoP4 - b[4]
	dst[5] = a[5] + twoP - b[5]
	dst[6] = a[6] + twoP - b[6]
	dst[7] = a[7] + twoP - b[7]
	feCarryWeak(dst)
}

// feNeg sets dst = -a mod p.
//
//ct:strict
//go:noinline
func feNeg(dst, a *fieldElem) {
	var z fieldElem
	feSub(dst, &z, a)
}

// feMul sets dst = a * b mod p with all output limbs strictly < 2^56.
//
//ct:strict
//go:noinline
func feMul(dst, a, b *fieldElem) {
	var pLo [15]uint64
	var pHi [15]uint64
	for i := range 8 { // ct:public-loop
		ai := a[i]
		for j := range 8 { // ct:public-loop
			hi, lo := bits.Mul64(ai, b[j])
			var c uint64
			pLo[i+j], c = bits.Add64(pLo[i+j], lo, 0)
			pHi[i+j], _ = bits.Add64(pHi[i+j], hi, c)
		}
	}
	// Fold degrees 8..11 using phi^2 == phi + 1 (mod p).
	for r := range 4 { // ct:public-loop
		sLo, sHi := pLo[8+r], pHi[8+r]
		var c1, c2 uint64
		pLo[r], c1 = bits.Add64(pLo[r], sLo, 0)
		pHi[r], _ = bits.Add64(pHi[r], sHi, c1)
		pLo[4+r], c2 = bits.Add64(pLo[4+r], sLo, 0)
		pHi[4+r], _ = bits.Add64(pHi[4+r], sHi, c2)
	}
	// Fold degrees 12..14 using phi^3 == 2*phi + 1 (mod p).
	for r := range 3 { // ct:public-loop
		sLo, sHi := pLo[12+r], pHi[12+r]
		var c1, c2, c3 uint64
		pLo[r], c1 = bits.Add64(pLo[r], sLo, 0)
		pHi[r], _ = bits.Add64(pHi[r], sHi, c1)
		pLo[4+r], c2 = bits.Add64(pLo[4+r], sLo, 0)
		pHi[4+r], _ = bits.Add64(pHi[4+r], sHi, c2)
		pLo[4+r], c3 = bits.Add64(pLo[4+r], sLo, 0)
		pHi[4+r], _ = bits.Add64(pHi[4+r], sHi, c3)
	}
	var carry uint64
	for i := range 8 { // ct:public-loop
		var c uint64
		pLo[i], c = bits.Add64(pLo[i], carry, 0)
		pHi[i] += c
		dst[i] = pLo[i] & mask56
		carry = (pLo[i] >> 56) | (pHi[i] << 8)
	}
	dst[0] += carry
	dst[4] += carry
	feCarryWeak(dst)
}

// feSqr sets dst = a^2 mod p.
//
//ct:strict
//go:noinline
func feSqr(dst, a *fieldElem) {
	feMul(dst, a, a)
}

// feMulSmall sets dst = a * c mod p where c < 2^20.
//
//ct:strict
//go:noinline
func feMulSmall(dst, a *fieldElem, c uint64) {
	var carry uint64
	for i := range 8 { // ct:public-loop
		hi, lo := bits.Mul64(a[i], c)
		lo, k := bits.Add64(lo, carry, 0)
		hi += k
		dst[i] = lo & mask56
		carry = (lo >> 56) | (hi << 8)
	}
	dst[0] += carry
	dst[4] += carry
	feCarryWeak(dst)
}

// feSqrN sets dst = a^(2^n) mod p for public n >= 1.
func feSqrN(dst, a *fieldElem, n int) {
	*dst = *a
	for range n { // ct:public-loop
		feSqr(dst, dst)
	}
}

// fePowPMinus3Div4 sets dst = a^((p-3)/4) mod p.
// (p-3)/4 = (2^223 - 1) * 2^223 + (2^222 - 1).
func fePowPMinus3Div4(dst, a *fieldElem) {
	var t2, t3, t6, t12, t24, t48, t96, t192, t222, t223, out fieldElem
	feSqr(&t2, a)
	feMul(&t2, &t2, a) // 2^2 - 1
	feSqr(&t3, &t2)
	feMul(&t3, &t3, a) // 2^3 - 1
	feSqrN(&t6, &t3, 3)
	feMul(&t6, &t6, &t3) // 2^6 - 1
	feSqrN(&t12, &t6, 6)
	feMul(&t12, &t12, &t6) // 2^12 - 1
	feSqrN(&t24, &t12, 12)
	feMul(&t24, &t24, &t12) // 2^24 - 1
	feSqrN(&t48, &t24, 24)
	feMul(&t48, &t48, &t24) // 2^48 - 1
	feSqrN(&t96, &t48, 48)
	feMul(&t96, &t96, &t48) // 2^96 - 1
	feSqrN(&t192, &t96, 96)
	feMul(&t192, &t192, &t96) // 2^192 - 1
	// 222 = 192 + 24 + 6
	feSqrN(&t222, &t192, 24)
	feMul(&t222, &t222, &t24)
	feSqrN(&t222, &t222, 6)
	feMul(&t222, &t222, &t6) // 2^222 - 1
	// 223 = 222 + 1
	feSqr(&t223, &t222)
	feMul(&t223, &t223, a) // 2^223 - 1
	// (2^223 - 1)*2^223 + (2^222 - 1)
	feSqrN(&out, &t223, 223)
	feMul(dst, &out, &t222)
}

// feInv sets dst = a^(p-2) mod p (0 maps to 0).
// Uses p - 2 = 4 * ((p-3)/4) + 1.
func feInv(dst, a *fieldElem) {
	var t fieldElem
	fePowPMinus3Div4(&t, a)
	feSqr(&t, &t)
	feSqr(&t, &t)
	feMul(dst, &t, a)
}

// feCanonicalize reduces dst into [0, p-1] in constant time.
//
//ct:strict
//go:noinline
func feCanonicalize(dst *fieldElem) {
	feCarryWeak(dst)
	var t fieldElem
	c := dst[0] + 1
	t[0] = c & mask56
	c >>= 56
	for i := 1; i < 4; i++ { // ct:public-loop
		v := dst[i] + c
		t[i] = v & mask56
		c = v >> 56
	}
	v4 := dst[4] + c + 1
	t[4] = v4 & mask56
	c = v4 >> 56
	for i := 5; i < 8; i++ { // ct:public-loop
		v := dst[i] + c
		t[i] = v & mask56
		c = v >> 56
	}
	mask := uint64(0) - c
	inv := ^mask
	for i := range 8 { // ct:public-loop
		dst[i] = (t[i] & mask) | (dst[i] & inv)
	}
}

// feToBytes encodes a field element canonically into 56 little-endian bytes.
//
//ct:strict
//go:noinline
func feToBytes(out *[56]byte, a *fieldElem) {
	t := *a
	feCanonicalize(&t)
	for i := range 8 { // ct:public-loop
		off := i * 7
		v := t[i]
		out[off+0] = byte(v & 0xFF)
		out[off+1] = byte((v >> 8) & 0xFF)
		out[off+2] = byte((v >> 16) & 0xFF)
		out[off+3] = byte((v >> 24) & 0xFF)
		out[off+4] = byte((v >> 32) & 0xFF)
		out[off+5] = byte((v >> 40) & 0xFF)
		out[off+6] = byte((v >> 48) & 0xFF)
	}
}

// feFromBytesStrict decodes 56 little-endian bytes into dst and returns 1 if the input
// is strictly canonical (< p) and 0 otherwise, in constant time.
//
//ct:strict
//go:noinline
func feFromBytesStrict(dst *fieldElem, src *[56]byte) uint8 {
	for i := range 8 { // ct:public-loop
		off := i * 7
		var tmp [8]byte
		tmp[0] = src[off+0]
		tmp[1] = src[off+1]
		tmp[2] = src[off+2]
		tmp[3] = src[off+3]
		tmp[4] = src[off+4]
		tmp[5] = src[off+5]
		tmp[6] = src[off+6]
		dst[i] = binary.LittleEndian.Uint64(tmp[:])
	}
	// dst >= p iff dst + 2^224 + 1 >= 2^448 (carry out of limb 7 is 1).
	c := (dst[0] + 1) >> 56
	for i := 1; i < 4; i++ { // ct:public-loop
		c = (dst[i] + c) >> 56
	}
	c = (dst[4] + c + 1) >> 56
	for i := 5; i < 8; i++ { // ct:public-loop
		c = (dst[i] + c) >> 56
	}
	return uint8((1 ^ c) & 1)
}

// feCMov sets dst = src if cond != 0, leaving dst unchanged if cond == 0, in constant time.
//
//ct:strict
//go:noinline
func feCMov(dst, src *fieldElem, cond uint8) {
	nonZero := uint64((cond | (^cond + 1)) >> 7)
	mask := uint64(0) - nonZero
	inv := ^mask
	for i := range 8 { // ct:public-loop
		dst[i] = (src[i] & mask) | (dst[i] & inv)
	}
}

// feEqual returns 1 if a == b (mod p) and 0 otherwise in constant time.
//
//ct:strict
//go:noinline
func feEqual(a, b *fieldElem) uint8 {
	var diff fieldElem
	feSub(&diff, a, b)
	return feIsZero(&diff)
}

// feIsZero returns 1 if a == 0 (mod p) and 0 otherwise in constant time.
//
//ct:strict
//go:noinline
func feIsZero(a *fieldElem) uint8 {
	t := *a
	feCanonicalize(&t)
	var acc uint64
	for i := range 8 { // ct:public-loop
		acc |= t[i]
	}
	nonZero := (acc | (^acc + 1)) >> 63
	return uint8((1 ^ nonZero) & 1)
}
