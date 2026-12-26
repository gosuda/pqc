package mldsa

import (
	"crypto/subtle"
	"runtime"

	"gosuda.org/pqc/internal/subtleext"
)

//go:noinline
func clearPoly(p *poly) {
	if p == nil {
		return
	}
	for n := range 256 {
		p[n] = 0
	}
	runtime.KeepAlive(p)
}

//go:noinline
func clearPolyL(v *[maxL]poly) {
	if v == nil {
		return
	}
	for j := range maxL {
		for n := range 256 {
			v[j][n] = 0
		}
	}
	runtime.KeepAlive(v)
}

//go:noinline
func clearPolyK(v *[maxK]poly) {
	if v == nil {
		return
	}
	for i := range maxK {
		for n := range 256 {
			v[i][n] = 0
		}
	}
	runtime.KeepAlive(v)
}

//go:noinline
func clearExpandedSK(sk *expandedSK) {
	if sk == nil {
		return
	}
	subtleext.Clear32(&sk.rho)
	subtleext.Clear32(&sk.key)
	subtleext.ClearBytes(sk.tr[:])
	clearPolyL(&sk.s1)
	clearPolyK(&sk.s2)
	clearPolyK(&sk.t0)
	runtime.KeepAlive(sk)
}

//go:noinline
func clearSignScratch(sc *signScratch) {
	if sc == nil {
		return
	}
	clearPolyL(&sc.s1Hat)
	clearPolyK(&sc.s2Hat)
	clearPolyK(&sc.t0Hat)
	subtleext.ClearBytes(sc.rhopp[:])
	subtleext.ClearBytes(sc.mu[:])
	clearPoly(&sc.c)
	clearPolyK(&sc.w)
	clearPolyL(&sc.z)
	subtleext.ClearBytes(sc.ctilde[:])
	runtime.KeepAlive(sc)
}

//go:noinline
func clearHints(h *[maxK][256]uint8) {
	if h == nil {
		return
	}
	for i := range maxK {
		for n := range 256 {
			h[i][n] = 0
		}
	}
	runtime.KeepAlive(h)
}

//go:noinline
func clearW1(w *[256]uint32) {
	if w == nil {
		return
	}
	for n := range 256 {
		w[n] = 0
	}
	runtime.KeepAlive(w)
}

func ctEqualZeroI32(v int32) bool {
	return subtle.ConstantTimeEq(v, 0) == 1
}

func ctEqualBytes(a, b []byte) bool {
	return subtle.ConstantTimeCompare(a, b) == 1
}
