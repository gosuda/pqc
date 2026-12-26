package kernels

import "math/bits"

const x448Mask56 uint64 = (1 << 56) - 1

// X448CarryWeak propagates carries across 8 radix-2^56 limbs using 2^448 == 2^224 + 1 (mod p).
// Guarantees 0 <= dst[i] < 2^56 for all i in 0..7 on all feAdd/feSub/feMul inputs.
//
//ct:strict
//go:noinline
func X448CarryWeak(dst *[8]uint64) {
	for range 2 { // ct:public-loop
		c := dst[0] >> 56
		dst[0] &= x448Mask56
		for i := 1; i < 8; i++ { // ct:public-loop
			v := dst[i] + c
			dst[i] = v & x448Mask56
			c = v >> 56
		}
		dst[0] += c
		dst[4] += c
	}
	c := dst[0] >> 56
	dst[0] &= x448Mask56
	for i := 1; i < 8; i++ { // ct:public-loop
		v := dst[i] + c
		dst[i] = v & x448Mask56
		c = v >> 56
	}
}

// X448FeMulPureGo computes dst = a * b mod (2^448 - 2^224 - 1) in radix-2^56 limbs.
//
//ct:strict
//go:noinline
func X448FeMulPureGo(dst, a, b *[8]uint64) {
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
	for r := range 4 { // ct:public-loop
		sLo, sHi := pLo[8+r], pHi[8+r]
		var c1, c2 uint64
		pLo[r], c1 = bits.Add64(pLo[r], sLo, 0)
		pHi[r], _ = bits.Add64(pHi[r], sHi, c1)
		pLo[4+r], c2 = bits.Add64(pLo[4+r], sLo, 0)
		pHi[4+r], _ = bits.Add64(pHi[4+r], sHi, c2)
	}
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
		lo := pLo[i]
		hi := pHi[i]
		sumLo := lo + carry
		dst[i] = sumLo & x448Mask56
		carry = X448CarryStep(lo, hi, carry)
	}
	dst[0] += carry
	dst[4] += carry
	X448CarryWeak(dst)
	for i := range 15 { // ct:public-loop
		pLo[i] = 0
		pHi[i] = 0
	}
}

// X448FeSqrPureGo computes dst = a^2 mod (2^448 - 2^224 - 1) in radix-2^56 limbs.
//
//ct:strict
//go:noinline
func X448FeSqrPureGo(dst, a *[8]uint64) {
	X448FeMulPureGo(dst, a, a)
}
