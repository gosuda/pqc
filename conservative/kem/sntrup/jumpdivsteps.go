package sntrup

import (
	"gosuda.org/pqc/conservative/internal/kernels"
	"gosuda.org/pqc/conservative/internal/subtleext"
)

const jumpDivBase = 64

type rqMat2 struct {
	u []int16
	v []int16
	q []int16
	r []int16
}

func takeI16(s []int16, n int) (head, tail []int16, ok bool) {
	if n < 0 || len(s) < n {
		return nil, nil, false
	}
	return s[:n], s[n:], true
}

func splitRQMat2(buf []int16, mLen int) (m rqMat2, rem []int16, ok bool) {
	var ok1, ok2, ok3, ok4 bool
	m.u, rem, ok1 = takeI16(buf, mLen)
	m.v, rem, ok2 = takeI16(rem, mLen)
	m.q, rem, ok3 = takeI16(rem, mLen)
	m.r, rem, ok4 = takeI16(rem, mLen)
	return m, rem, ok1 && ok2 && ok3 && ok4
}

func rqPolyMulInto(p Parameters, dst, a, b []int16) {
	clear(dst)
	lim := len(dst)
	for i, ai := range a {
		if i >= lim {
			break
		}
		a32 := int32(ai)
		dRem := dst[i:]
		for j, bj := range b {
			if j >= len(dRem) {
				break
			}
			dRem[j] = fqFreeze(p, int32(dRem[j])+a32*int32(bj))
		}
	}
}

func rqPolyMulAddInto(p Parameters, dst, a, b []int16) {
	lim := len(dst)
	for i, ai := range a {
		if i >= lim {
			break
		}
		a32 := int32(ai)
		dRem := dst[i:]
		for j, bj := range b {
			if j >= len(dRem) {
				break
			}
			dRem[j] = fqFreeze(p, int32(dRem[j])+a32*int32(bj))
		}
	}
}

func rqSwapSlices(a, b []int16, swapMask int16) {
	for i := range a {
		if i >= len(b) {
			break
		}
		d := (a[i] ^ b[i]) & swapMask
		a[i] ^= d
		b[i] ^= d
	}
}

func rqCombSlice(p Parameters, dst, src []int16, fg0 [2]int32) {
	f0, g0 := fg0[0], fg0[1]
	for i := range dst {
		if i >= len(src) {
			break
		}
		dst[i] = fqFreeze(p, f0*int32(dst[i])-g0*int32(src[i]))
	}
}

func rqShiftUpOne(s []int16) {
	if len(s) == 0 {
		return
	}
	copy(s[1:], s)
	s[0] = 0
}

func rqShiftDownOne(s []int16) {
	if len(s) == 0 {
		return
	}
	copy(s, s[1:])
	s[len(s)-1] = 0
}

// rqDivStepsBase executes t <= jumpDivBase constant-time divsteps on in.f, in.g of length t
// and writes the resulting 2x2 polynomial transition matrix into m (each entry length t+1).
func rqDivStepsBase(in rqJumpIn, m rqMat2) int32 {
	t := int(in.t)
	delta := in.delta
	inF, inG := in.f, in.g
	if t <= 0 || t > jumpDivBase || len(inF) < t || len(inG) < t {
		return delta
	}
	var fArr, gArr [jumpDivBase]int16
	f, g := fArr[:t], gArr[:t]
	copy(f, inF[:t])
	copy(g, inG[:t])
	mU, mV, mQ, mR := m.u, m.v, m.q, m.r
	clear(mU)
	clear(mV)
	clear(mQ)
	clear(mR)
	if len(mU) > 0 && len(mR) > 0 {
		mU[0] = 1
		mR[0] = 1
	}
	for range t {
		packed := kernels.DivStepInner(delta, gArr[0])
		swap := uint16((packed >> 31) & 1)
		delta = int32(subtleext.ToI16(uint16(packed & 0xFFFF)))
		swapMask := subtleext.ToI16(subtleext.SelectMaskU16(swap))
		rqSwapSlices(f, g, swapMask)
		rqSwapSlices(m.u, m.q, swapMask)
		rqSwapSlices(m.v, m.r, swapMask)
		fg0 := [2]int32{int32(fArr[0]), int32(gArr[0])}
		rqCombSlice(in.p, g, f, fg0)
		rqShiftDownOne(g)
		rqCombSlice(in.p, m.q, m.u, fg0)
		rqCombSlice(in.p, m.r, m.v, fg0)
		rqShiftUpOne(m.u)
		rqShiftUpOne(m.v)
	}
	clear(fArr[:])
	clear(gArr[:])
	return delta
}

func rqApplyMatShift(p Parameters, m rqMat2, inOut [2][2][]int16, tmp []int16) {
	inFG, outFG := inOut[0], inOut[1]
	shift := len(inFG[0]) - len(outFG[0])
	fullLen := len(inFG[0]) + shift
	t1, _, ok := takeI16(tmp, fullLen)
	if !ok || shift < 0 || shift > len(t1) {
		return
	}
	rqPolyMulInto(p, t1, m.u, inFG[0])
	rqPolyMulAddInto(p, t1, m.v, inFG[1])
	copy(outFG[0], t1[shift:])

	rqPolyMulInto(p, t1, m.q, inFG[0])
	rqPolyMulAddInto(p, t1, m.r, inFG[1])
	copy(outFG[1], t1[shift:])
	clear(t1)
}

func rqMulMat2(p Parameters, out, m2, m1 rqMat2) {
	rqPolyMulInto(p, out.u, m2.u, m1.u)
	rqPolyMulAddInto(p, out.u, m2.v, m1.q)

	rqPolyMulInto(p, out.v, m2.u, m1.v)
	rqPolyMulAddInto(p, out.v, m2.v, m1.r)

	rqPolyMulInto(p, out.q, m2.q, m1.u)
	rqPolyMulAddInto(p, out.q, m2.r, m1.q)

	rqPolyMulInto(p, out.r, m2.q, m1.v)
	rqPolyMulAddInto(p, out.r, m2.r, m1.r)
}

type rqJumpIn struct {
	p     Parameters
	t     int32
	delta int32
	f     []int16
	g     []int16
}

func splitJumpScratch(scratch []int16, j, k int) (m1, m2 rqMat2, fMid, gMid, rem []int16, ok bool) {
	var ok1, ok2, ok3, ok4 bool
	m1, rem, ok1 = splitRQMat2(scratch, j+1)
	m2, rem, ok2 = splitRQMat2(rem, k+1)
	fMid, rem, ok3 = takeI16(rem, k)
	gMid, rem, ok4 = takeI16(rem, k)
	return m1, m2, fMid, gMid, rem, ok1 && ok2 && ok3 && ok4
}

// rqJumpDivSteps implements Bernstein-Yang constant-time JumpDivSteps over GF(q)[x]
// using caller-supplied scratch (0 heap allocations) and verified kernels.DivStepInner.
func rqJumpDivSteps(in rqJumpIn, out rqMat2, scratch []int16) int32 {
	t := int(in.t)
	if t <= jumpDivBase {
		return rqDivStepsBase(in, out)
	}
	j := t >> 1
	k := t - j

	m1, m2, fMid, gMid, rem, okS := splitJumpScratch(scratch, j, k)
	fLo, _, okF := takeI16(in.f, j)
	gLo, _, okG := takeI16(in.g, j)
	if !okS || !okF || !okG {
		return in.delta
	}

	delta := rqJumpDivSteps(rqJumpIn{p: in.p, t: int32(j & 0x7FFFFFFF), delta: in.delta, f: fLo, g: gLo}, m1, rem)
	rqApplyMatShift(in.p, m1, [2][2][]int16{{in.f, in.g}, {fMid, gMid}}, rem)
	delta = rqJumpDivSteps(rqJumpIn{p: in.p, t: int32(k & 0x7FFFFFFF), delta: delta, f: fMid, g: gMid}, m2, rem)
	rqMulMat2(in.p, out, m2, m1)
	return delta
}

func evalJumpFinalF0(p Parameters, mOut rqMat2, fg [2][]int16, t int) int16 {
	var f0Final int32
	for i, fv := range fg[0] {
		if ui := t - i; ui >= 0 && ui < len(mOut.u) {
			f0Final = int32(fqFreeze(p, f0Final+int32(mOut.u[ui])*int32(fv)))
		}
	}
	for i, gv := range fg[1] {
		if vi := t - i; vi >= 0 && vi < len(mOut.v) {
			f0Final = int32(fqFreeze(p, f0Final+int32(mOut.v[vi])*int32(gv)))
		}
	}
	return subtleext.ToI16(uint16(f0Final & 0xFFFF))
}

func initRQJumpPolys(p Parameters, fBuf, gBuf *[2 * maxP]int16, in *[maxP]int8) bool {
	n := p.p
	if n <= 1 || n > maxP {
		return false
	}
	fSl := fBuf[:n+1]
	gSl := gBuf[:n]
	fSl[0] = 1
	fSl[n-1] = -1
	fSl[n] = -1
	for i := range n {
		if idx := n - 1 - i; idx >= 0 && idx < len(gSl) {
			gSl[idx] = fqFreeze(p, 3*int32(in[i]))
		}
	}
	return true
}

// rqRecip3Jump computes out = (3*in)^(-1) in R/q via constant-time Bernstein-Yang JumpDivSteps.
func rqRecip3Jump(p Parameters, out *[maxP]int16, in *[maxP]int8) bool {
	n := p.p
	var fBuf, gBuf [2 * maxP]int16
	if n <= 1 || n > maxP || !initRQJumpPolys(p, &fBuf, &gBuf, in) {
		return false
	}
	t := 2*n - 1
	var outPool [4 * (2 * maxP)]int16
	var scratch [16 * (2 * maxP)]int16
	mOut, _, okM := splitRQMat2(outPool[:], t+1)
	if !okM {
		return false
	}
	delta := rqJumpDivSteps(rqJumpIn{p: p, t: int32(t & 0x7FFFFFFF), delta: 1, f: fBuf[:t], g: gBuf[:t]}, mOut, scratch[:])
	f0Final := evalJumpFinalF0(p, mOut, [2][]int16{fBuf[:n+1], gBuf[:n]}, t)
	scale := int32(fqRecip(p, f0Final))
	for i := range n {
		if idx := n - i; idx >= 0 && idx < len(mOut.v) {
			out[i] = fqFreeze(p, scale*int32(mOut.v[idx]))
		}
	}
	ok := sntrupRecipCheck(delta)
	clear(fBuf[:])
	clear(gBuf[:])
	clear(outPool[:])
	clear(scratch[:])
	return ok
}
