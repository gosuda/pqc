//go:build arm64 && !purego && go1.27

package kernels

import "gosuda.org/pqc/conservative/internal/cpu"

//go:noescape
func sntrupPolyMulAcc16Asm(dst *[16]int32, a *[16]int16, b int16)

// SNTRUPPolyMulAcc16 adds a[i]*int32(b) into dst[i] for i in 0..15.
func SNTRUPPolyMulAcc16(dst *[16]int32, a *[16]int16, b int16) {
	if cpu.HasARM64ASIMD() { // ct:public-branch(cpu-dispatch)
		sntrupPolyMulAcc16Asm(dst, a, b)
		return
	}
	SNTRUPPolyMulAcc16PureGo(dst, a, b)
}
