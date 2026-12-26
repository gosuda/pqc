package kernels

// SNTRUPPolyMulAcc16PureGo adds a[i]*int32(b) into dst[i] for i in 0..15 in constant time.
//
//ct:strict
//go:noinline
func SNTRUPPolyMulAcc16PureGo(dst *[16]int32, a *[16]int16, b int16) {
	b32 := int32(b)
	for i := range 16 { // ct:public-loop
		dst[i] += int32(a[i]) * b32
	}
}
