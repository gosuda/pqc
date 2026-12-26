//go:build arm64 && !purego && go1.27

package kernels

import "gosuda.org/pqc/conservative/internal/cpu"

//go:noescape
func sntrupPolyMulAcc16Asm(dst *[16]int32, a *[16]int16, b int16)

//go:noescape
func x448FeMulAsm(dst, a, b *[8]uint64)

//go:noescape
func x448FeSqrAsm(dst, a *[8]uint64)

// SNTRUPPolyMulAcc16 adds a[i]*int32(b) into dst[i] for i in 0..15.
func SNTRUPPolyMulAcc16(dst *[16]int32, a *[16]int16, b int16) {
	if cpu.HasARM64ASIMD() { // ct:public-branch(cpu-dispatch)
		sntrupPolyMulAcc16Asm(dst, a, b)
		return
	}
	SNTRUPPolyMulAcc16PureGo(dst, a, b)
}

// X448FeMul computes dst = a * b mod (2^448 - 2^224 - 1).
func X448FeMul(dst, a, b *[8]uint64) {
	x448FeMulAsm(dst, a, b)
}

// X448FeSqr computes dst = a^2 mod (2^448 - 2^224 - 1).
func X448FeSqr(dst, a *[8]uint64) {
	x448FeSqrAsm(dst, a)
}
