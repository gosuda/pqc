//go:build purego || (!amd64 && !(arm64 && go1.27))

package kernels

// SNTRUPPolyMulAcc16 adds a[i]*int32(b) into dst[i] for i in 0..15.
func SNTRUPPolyMulAcc16(dst *[16]int32, a *[16]int16, b int16) {
	SNTRUPPolyMulAcc16PureGo(dst, a, b)
}

// X448FeMul computes dst = a * b mod (2^448 - 2^224 - 1).
func X448FeMul(dst, a, b *[8]uint64) {
	X448FeMulPureGo(dst, a, b)
}

// X448FeSqr computes dst = a^2 mod (2^448 - 2^224 - 1).
func X448FeSqr(dst, a *[8]uint64) {
	X448FeSqrPureGo(dst, a)
}
