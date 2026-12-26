package mlkem

import "runtime"

//go:noinline
func clearPoly(p *poly) {
	if p == nil {
		return
	}
	for i := range 256 {
		p[i] = 0
	}
	runtime.KeepAlive(p)
}

//go:noinline
func clearPolyVec(v *[maxK]poly) {
	if v == nil {
		return
	}
	for i := range maxK {
		for j := range 256 {
			v[i][j] = 0
		}
	}
	runtime.KeepAlive(v)
}
