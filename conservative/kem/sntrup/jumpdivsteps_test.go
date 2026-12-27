package sntrup

import (
	"testing"

	"gosuda.org/pqc/conservative/internal/kernels"
	"gosuda.org/pqc/conservative/internal/subtleext"
)

type rqDivState struct {
	f [maxP + 1]int16
	g [maxP + 1]int16
	v [maxP + 1]int16
	r [maxP + 1]int16
}

func rqDivStep(p Parameters, st *rqDivState, delta int32) int32 {
	n := p.p
	if n <= 1 || n > maxP {
		return delta
	}
	f, g, v, r := st.f[:n+1], st.g[:n+1], st.v[:n+1], st.r[:n+1]
	for i := n; i >= 1; i-- {
		v[i] = v[i-1]
	}
	v[0] = 0
	packed := kernels.DivStepInner(delta, g[0])
	swap := uint16((packed >> 31) & 1)
	delta = int32(subtleext.ToI16(uint16(packed & 0xFFFF)))
	swapMask := subtleext.ToI16(subtleext.SelectMaskU16(swap))
	for i := range f {
		df := (f[i] ^ g[i]) & swapMask
		f[i] ^= df
		g[i] ^= df
		dv := (v[i] ^ r[i]) & swapMask
		v[i] ^= dv
		r[i] ^= dv
	}
	f0, g0 := int32(f[0]), int32(g[0])
	for i := range f {
		g[i] = fqFreeze(p, f0*int32(g[i])-g0*int32(f[i]))
		r[i] = fqFreeze(p, f0*int32(r[i])-g0*int32(v[i]))
	}
	copy(g[:n], g[1:n+1])
	g[n] = 0
	return delta
}

// rqRecip3Scalar computes out = (3*in)^(-1) in R/q via scalar divsteps (reference for JumpDivSteps tests).
func rqRecip3Scalar(p Parameters, out *[maxP]int16, in *[maxP]int8) bool {
	n := p.p
	if n <= 1 || n > maxP {
		return false
	}
	var st rqDivState
	st.r[0] = 1
	st.f[0] = 1
	st.f[n-1] = -1
	st.f[n] = -1
	for i := range n {
		if idx := uint(n - 1 - i); idx < maxP {
			st.g[idx] = fqFreeze(p, 3*int32(in[i]))
		}
	}
	delta := int32(1)
	for range 2*n - 1 {
		delta = rqDivStep(p, &st, delta)
	}
	scale := int32(fqRecip(p, st.f[0]))
	for i := range n {
		if idx := uint(n - 1 - i); idx < maxP {
			out[i] = fqFreeze(p, scale*int32(st.v[idx]))
		}
	}
	ok := sntrupRecipCheck(delta)
	subtleext.ClearI16(st.f[:])
	subtleext.ClearI16(st.g[:])
	subtleext.ClearI16(st.v[:])
	subtleext.ClearI16(st.r[:])
	return ok
}

func TestSNTRUPJumpDivStepsZeroPivotParity(t *testing.T) {
	for _, p := range []Parameters{SNTRUP761(), SNTRUP1013(), SNTRUP1277()} {
		// Construct a small polynomial with trailing zero coefficients (zero-pivot g[0] == 0 in reversed poly).
		var f [maxP]int8
		f[0] = 1
		f[1] = -1
		f[3] = 1
		f[p.p-1] = 0 // forces g_0[0] == 0!
		f[p.p-2] = 0 // forces g_0[1] == 0!
		f[p.p-3] = 1

		var outJump, outScalar [maxP]int16
		okJ := rqRecip3Jump(p, &outJump, &f)
		okS := rqRecip3Scalar(p, &outScalar, &f)
		if okJ != okS || !okJ {
			t.Fatalf("%s zero-pivot invertibility mismatch: jump=%v scalar=%v", p.name, okJ, okS)
		}
		for i := range p.p {
			if outJump[i] != outScalar[i] {
				t.Fatalf("%s coeff[%d]: jump=%d scalar=%d", p.name, i, outJump[i], outScalar[i])
			}
		}
	}
}
