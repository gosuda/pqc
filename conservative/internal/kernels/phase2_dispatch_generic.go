//go:build purego || (!amd64 && !(arm64 && go1.27))

package kernels

// SNTRUPPolyMulAcc16 adds a[i]*int32(b) into dst[i] for i in 0..15.
func SNTRUPPolyMulAcc16(dst *[16]int32, a *[16]int16, b int16) {
	SNTRUPPolyMulAcc16PureGo(dst, a, b)
}
