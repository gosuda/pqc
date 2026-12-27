package x448

import (
	"encoding/binary"
	"math/bits"

	"gosuda.org/pqc/internal/kernels"
	"gosuda.org/pqc/internal/subtleext"
)

const mask56 uint64 = (1 << 56) - 1

type fieldElem [8]uint64

func feZero(dst *fieldElem) {
	for i := range 8 { // ct:public-loop
		dst[i] = 0
	}
}

func feOne(dst *fieldElem) {
	dst[0] = 1
	for i := 1; i < 8; i++ { // ct:public-loop
		dst[i] = 0
	}
}

//ct:strict
//go:noinline
func feAdd(dst, a, b *fieldElem) {
	for i := range 8 { // ct:public-loop
		dst[i] = a[i] + b[i]
	}
	kernels.X448CarryWeak((*[8]uint64)(dst))
}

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
	kernels.X448CarryWeak((*[8]uint64)(dst))
}

func feMul(dst, a, b *fieldElem) {
	kernels.X448FeMul((*[8]uint64)(dst), (*[8]uint64)(a), (*[8]uint64)(b))
}

func feSqr(dst, a *fieldElem) {
	kernels.X448FeSqr((*[8]uint64)(dst), (*[8]uint64)(a))
}

//ct:strict
//go:noinline
func feMulA24(dst, a *fieldElem) {
	const a24 uint64 = 39081
	var carry uint64
	for i := range 8 { // ct:public-loop
		hi, lo := bits.Mul64(a[i], a24)
		lo, k := bits.Add64(lo, carry, 0)
		hi += k
		dst[i] = lo & mask56
		carry = (lo >> 56) | (hi << 8)
	}
	dst[0] += carry
	dst[4] += carry
	kernels.X448CarryWeak((*[8]uint64)(dst))
}

//ct:strict
//go:noinline
func feCSwap(swap uint8, a, b *fieldElem) {
	s := uint64(subtleext.IsNonZeroU32(uint32(swap)))
	for i := range 8 { // ct:public-loop
		ai, bi := a[i], b[i]
		a[i] = kernels.X448CSwapLimb(ai, bi, s)
		b[i] = kernels.X448CSwapLimb(bi, ai, s)
	}
}

func feSqrN(dst, a *fieldElem, n int) {
	*dst = *a
	for range n { // ct:public-loop
		feSqr(dst, dst)
	}
}

// feInv computes a^(p-2) mod p using p - 2 = 4*((p-3)/4) + 1.
func feInv(dst, a *fieldElem) {
	var t2, t3, t6, t12, t24, t48, t96, t192, t222, t223, out fieldElem
	feSqr(&t2, a)
	feMul(&t2, &t2, a)
	feSqr(&t3, &t2)
	feMul(&t3, &t3, a)
	feSqrN(&t6, &t3, 3)
	feMul(&t6, &t6, &t3)
	feSqrN(&t12, &t6, 6)
	feMul(&t12, &t12, &t6)
	feSqrN(&t24, &t12, 12)
	feMul(&t24, &t24, &t12)
	feSqrN(&t48, &t24, 24)
	feMul(&t48, &t48, &t24)
	feSqrN(&t96, &t48, 48)
	feMul(&t96, &t96, &t48)
	feSqrN(&t192, &t96, 96)
	feMul(&t192, &t192, &t96)
	feSqrN(&t222, &t192, 24)
	feMul(&t222, &t222, &t24)
	feSqrN(&t222, &t222, 6)
	feMul(&t222, &t222, &t6)
	feSqr(&t223, &t222)
	feMul(&t223, &t223, a)
	feSqrN(&out, &t223, 223)
	feMul(&out, &out, &t222)
	feSqr(&out, &out)
	feSqr(&out, &out)
	feMul(dst, &out, a)
	for _, fe := range []*fieldElem{&t2, &t3, &t6, &t12, &t24, &t48, &t96, &t192, &t222, &t223, &out} {
		subtleext.ClearU64(fe[:])
	}
}

//ct:strict
//go:noinline
func feFromBytes(dst *fieldElem, src *[56]byte) {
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
}

//ct:strict
//go:noinline
func feToBytes(out *[56]byte, a *fieldElem) {
	t := *a
	kernels.X448CarryWeak((*[8]uint64)(&t))
	var cand fieldElem
	c := t[0] + 1
	cand[0] = c & mask56
	c >>= 56
	for i := 1; i < 4; i++ { // ct:public-loop
		v := t[i] + c
		cand[i] = v & mask56
		c = v >> 56
	}
	v4 := t[4] + c + 1
	cand[4] = v4 & mask56
	c = v4 >> 56
	for i := 5; i < 8; i++ { // ct:public-loop
		v := t[i] + c
		cand[i] = v & mask56
		c = v >> 56
	}
	mask := uint64(0) - c
	inv := ^mask
	for i := range 8 { // ct:public-loop
		t[i] = (cand[i] & mask) | (t[i] & inv)
	}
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
