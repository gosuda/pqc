package sntrup

import (
	"gosuda.org/pqc/conservative/internal/kernels"
	"gosuda.org/pqc/conservative/internal/subtleext"
)

func fqFreeze(p Parameters, a int32) int16 {
	switch p.id {
	case paramID761:
		return kernels.FqFreeze4591(a)
	case paramID1013:
		return kernels.FqFreeze7177(a)
	default:
		return kernels.FqFreeze7879(a)
	}
}

func f3ToI8(v int16) int8 {
	return subtleext.ToI8(uint8(int32(v) & 0xFF))
}

// fqRecip computes a^(q-2) mod q in constant time (0 maps to 0).
func fqRecip(p Parameters, a int16) int16 {
	exp := uint32((p.q - 2) & 0xFFFF)
	res := int16(1)
	base := a
	for range 13 { // ct:public-loop
		bit := uint16(exp & 1)
		prod := fqFreeze(p, int32(res)*int32(base))
		res = subtleext.SelectI16(bit, prod, res)
		base = fqFreeze(p, int32(base)*int32(base))
		exp >>= 1
	}
	return res
}

// r3Mul computes h = f * g in R/3 = Z_3[x]/(x^p - x - 1) in constant time.
func r3Mul(p Parameters, out, f, g *[maxP]int8) {
	n := p.p
	if n <= 1 || n > maxP {
		return
	}
	var fg [2*maxP - 1]int16
	for i := range n {
		fi := int16(f[i])
		for j := range n {
			fg[i+j] += fi * int16(g[j])
		}
	}
	for i := range n - 1 {
		v := fg[n+i]
		fg[i] += v
		fg[i+1] += v
	}
	for i := range n {
		out[i] = f3ToI8(kernels.F3Freeze(fg[i]))
	}
}

func mulAccRow(fgCur []int32, fCur []int16, gi int16) {
	for len(fgCur) >= 16 && len(fCur) >= 16 {
		kernels.SNTRUPPolyMulAcc16((*[16]int32)(fgCur[:16]), (*[16]int16)(fCur[:16]), gi)
		fgCur = fgCur[16:]
		fCur = fCur[16:]
	}
	rem := min(len(fgCur), len(fCur))
	fgCur = fgCur[:rem]
	fCur = fCur[:rem]
	for j := range fgCur {
		fgCur[j] += int32(fCur[j]) * int32(gi)
	}
}

// rqMulSmall computes h = f * g in R/q = Z_q[x]/(x^p - x - 1) using SNTRUPPolyMulAcc16.
func rqMulSmall(p Parameters, out, f *[maxP]int16, g *[maxP]int8) {
	n := p.p
	if n <= 1 || n > maxP {
		return
	}
	var fg [2*maxP + 16]int32
	var fPad [maxP + 16]int16
	copy(fPad[:n], f[:n])

	for i := range n {
		mulAccRow(fg[i:i+n], fPad[:n], int16(g[i]))
	}
	for i := range n - 1 {
		v := fg[n+i]
		fg[i] += v
		fg[i+1] += v
	}
	for i := range n {
		out[i] = fqFreeze(p, fg[i])
	}
	clear(fg[:])
	clear(fPad[:])
}

// sntrupRecipCheck is the audited declassification boundary for R3/Rq invertibility checks
// in key generation (verified by Binsec/Rel with relational declassification).
//
//go:noinline
func sntrupRecipCheck(delta int32) bool {
	return subtleext.DeclassifyBool(delta == 0, "sntrup_recip_check")
}

const r3Words = (maxP + 64) / 64

type r3Lane struct {
	fp, fm uint64
	gp, gm uint64
	vp, vm uint64
	rp, rm uint64
}

type r3Coeffs struct {
	fp0, fm0 uint64
	gp0, gm0 uint64
}

func (c r3Coeffs) linComb(g, f [2]uint64) (uint64, uint64) {
	gp, gm := g[0], g[1]
	fp, fm := f[0], f[1]
	ap := (gp & c.fp0) | (gm & c.fm0)
	am := (gm & c.fp0) | (gp & c.fm0)
	bp := (fp & c.gm0) | (fm & c.gp0)
	bm := (fm & c.gm0) | (fp & c.gp0)
	s0 := ap ^ bp
	s1 := am ^ bm
	return (s0 &^ s1) | (am & bm), (s1 &^ s0) | (ap & bp)
}

func r3DivStepCoeffs(lane0 r3Lane, delta int32) (int32, uint64, r3Coeffs) {
	g0Init := int16(lane0.gp&1) - int16(lane0.gm&1)
	packed := kernels.DivStepInner(delta, g0Init)
	delta = int32(subtleext.ToI16(uint16(packed & 0xFFFF)))
	swapMask := uint64(0) - uint64((packed>>31)&1)
	fp := lane0.fp ^ ((lane0.fp ^ lane0.gp) & swapMask)
	fm := lane0.fm ^ ((lane0.fm ^ lane0.gm) & swapMask)
	gp := lane0.gp ^ ((lane0.fp ^ lane0.gp) & swapMask)
	gm := lane0.gm ^ ((lane0.fm ^ lane0.gm) & swapMask)
	c := r3Coeffs{
		fp0: uint64(0) - (fp & 1),
		fm0: uint64(0) - (fm & 1),
		gp0: uint64(0) - (gp & 1),
		gm0: uint64(0) - (gm & 1),
	}
	return delta, swapMask, c
}

func r3DivStepBit(lanes []r3Lane, delta int32) int32 {
	if len(lanes) == 0 {
		return delta
	}
	delta, swapMask, c := r3DivStepCoeffs(lanes[0], delta)
	var carryVP, carryVM uint64
	for i := range lanes {
		l := lanes[i]
		vp := (l.vp << 1) | carryVP
		vm := (l.vm << 1) | carryVM
		carryVP, carryVM = l.vp>>63, l.vm>>63

		dfp := (l.fp ^ l.gp) & swapMask
		dfm := (l.fm ^ l.gm) & swapMask
		fp, gp := l.fp^dfp, l.gp^dfp
		fm, gm := l.fm^dfm, l.gm^dfm

		dvp := (vp ^ l.rp) & swapMask
		dvm := (vm ^ l.rm) & swapMask
		vp, rp := vp^dvp, l.rp^dvp
		vm, rm := vm^dvm, l.rm^dvm

		ngp, ngm := c.linComb([2]uint64{gp, gm}, [2]uint64{fp, fm})
		nrp, nrm := c.linComb([2]uint64{rp, rm}, [2]uint64{vp, vm})
		lanes[i] = r3Lane{fp: fp, fm: fm, gp: ngp, gm: ngm, vp: vp, vm: vm, rp: nrp, rm: nrm}
	}
	var carryGP, carryGM uint64
	for i := len(lanes) - 1; i >= 0; i-- {
		gp, gm := lanes[i].gp, lanes[i].gm
		lanes[i].gp = (gp >> 1) | carryGP
		lanes[i].gm = (gm >> 1) | carryGM
		carryGP, carryGM = gp<<63, gm<<63
	}
	return delta
}

func initR3BitState(st *[r3Words]r3Lane, in *[maxP]int8, n int) int {
	if n <= 1 || n > maxP {
		return 0
	}
	st[0].rp = 1
	st[0].fp = 1
	st[(n-1)>>6].fm |= uint64(1) << uint8((n-1)&63)
	st[n>>6].fm |= uint64(1) << uint8(n&63)
	for i := range n {
		idx := n - 1 - i
		if wIdx := idx >> 6; wIdx >= 0 && wIdx < r3Words {
			v16 := int16(in[i])
			neg := uint64((v16 >> 15) & 1)
			pos := uint64(v16&1) ^ neg
			sh := uint8(idx & 63)
			st[wIdx].gp |= pos << sh
			st[wIdx].gm |= neg << sh
		}
	}
	return (n + 64) >> 6
}

// r3Recip computes out = in^(-1) in R/3 via bitsliced Bernstein-Yang constant-time divsteps.
func r3Recip(p Parameters, out, in *[maxP]int8) bool {
	n := p.p
	if n <= 1 || n > maxP {
		return false
	}
	var st [r3Words]r3Lane
	words := initR3BitState(&st, in, n)
	if words <= 0 || words > r3Words {
		return false
	}
	lanes := st[:words]
	delta := int32(1)
	for range 2*n - 1 {
		delta = r3DivStepBit(lanes, delta)
	}
	f0 := int8(st[0].fp&1) - int8(st[0].fm&1)
	for i := range n {
		idx := n - 1 - i
		if wIdx := idx >> 6; wIdx >= 0 && wIdx < r3Words {
			sh := uint8(idx & 63)
			vp := int8((st[wIdx].vp >> sh) & 1)
			vm := int8((st[wIdx].vm >> sh) & 1)
			out[i] = f0 * (vp - vm)
		}
	}
	ok := sntrupRecipCheck(delta)
	clear(st[:])
	return ok
}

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

// rqRecip3 computes out = (3*in)^(-1) in R/q via constant-time Bernstein-Yang JumpDivSteps.
func rqRecip3(p Parameters, out *[maxP]int16, in *[maxP]int8) bool {
	return rqRecip3Jump(p, out, in)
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
	clear(st.f[:])
	clear(st.g[:])
	clear(st.v[:])
	clear(st.r[:])
	return ok
}

// roundPoly rounds each coefficient in R/q to the nearest multiple of 3.
func roundPoly(p Parameters, out, in *[maxP]int16) {
	n := p.p
	if n <= 0 || n > maxP {
		return
	}
	for i := range n {
		a := in[i]
		out[i] = a - kernels.F3Freeze(a)
	}
}

func sortU32ComparePass(x *[maxP]uint32, n, p int) {
	if n <= 0 || n > maxP || p <= 0 || p >= n {
		return
	}
	lo, hi := x[:n-p], x[p:n]
	if len(lo) != len(hi) {
		return
	}
	for i := range lo {
		if (i & p) == 0 {
			minmaxU32(&lo[i], &hi[i])
		}
	}
}

func sortMergeLayer(x []uint32, iStart, p, q int) int {
	n := len(x)
	if p <= 0 || q <= p || q >= n || iStart < 0 {
		return iStart
	}
	i := iStart
	for ; i < n-q; i++ {
		if (i & p) == 0 {
			sortMergeElemSlice(x, i, p, q)
		}
	}
	return i
}

func sortMergeElemSlice(x []uint32, i, p, q int) {
	idx := i + p
	if idx < 0 || idx >= len(x) {
		return
	}
	a := x[idx]
	for r := q; r > p && r > 0; r >>= 1 {
		if idxR := i + r; idxR >= 0 && idxR < len(x) {
			minmaxU32(&a, &x[idxR])
		}
	}
	x[idx] = a
}

// uint32Sort implements DJB's O(n log^2 n) constant-time sorting network over x[:n].
func uint32Sort(x *[maxP]uint32, n int) {
	if n < 2 || n > maxP {
		return
	}
	xs := x[:n]
	top := 1
	for top < n-top {
		top += top
	}
	for p := top; p > 0; p >>= 1 {
		if p >= n {
			continue
		}
		sortU32ComparePass(x, n, p)
		i := 0
		for q := top; q > p; q >>= 1 {
			i = sortMergeLayer(xs, i, p, q)
		}
	}
}

func minmaxU32(a, b *uint32) {
	va := *a
	vb := *b
	diff := uint64(vb) - uint64(va)
	borrow := uint32(diff >> 63)
	mask := uint32(0) - borrow
	x := (va ^ vb) & mask
	*a = va ^ x
	*b = vb ^ x
}

// shortFromList converts p uniform uint32 values into a weight-w short polynomial in {-1, 0, 1}.
func shortFromList(p Parameters, out *[maxP]int8, list *[maxP]uint32) {
	n, w := p.p, p.w
	if w < 0 || w > n || n > maxP {
		return
	}
	var sorted [maxP]uint32
	for i := range w {
		sorted[i] = list[i] & 0xFFFFFFFE
	}
	for i := w; i < n; i++ {
		sorted[i] = (list[i] & 0xFFFFFFFD) | 1
	}
	uint32Sort(&sorted, n)
	for i := range n {
		out[i] = int8(sorted[i]&3) - 1
	}
	clear(sorted[:])
}

// smallFromList converts p uniform uint32 values into a small polynomial in {-1, 0, 1} per libntruprime.
func smallFromList(p Parameters, out *[maxP]int8, list *[maxP]uint32) {
	n := p.p
	if n <= 0 || n > maxP {
		return
	}
	for i := range n {
		v := (uint64(list[i]&0x3FFFFFFF) * 3) >> 30
		out[i] = int8(v&3) - 1
	}
}

// weightMask returns 1 if the Hamming weight of r equals p.w and 0 otherwise, in constant time.
func weightMask(p Parameters, r *[maxP]int8) uint8 {
	n := p.p
	if n <= 0 || n > maxP {
		return 0
	}
	var wt uint32
	for i := range n {
		wt += uint32(r[i] & 1)
	}
	diff := wt ^ uint32(p.w&0xFFFF)
	return 1 ^ subtleext.IsNonZeroU32(diff)
}
