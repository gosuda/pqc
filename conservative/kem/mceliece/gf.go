package mceliece

import (
	"slices"

	"gosuda.org/pqc/conservative/internal/subtleext"
)

//ct:strict
//go:noinline
func gfMul12(a, b uint16) uint16 {
	var prod uint32
	a32 := uint32(a)
	b32 := uint32(b)
	for i := range 12 { // ct:public-loop
		sh := uint8(i & 31)
		mask := uint32(0) - ((b32 >> sh) & 1)
		prod ^= (a32 << sh) & mask
	}
	for step := range 11 { // ct:public-loop
		bit := 22 - step
		mask := uint32(0) - ((prod >> uint8(bit&31)) & 1)
		prod ^= (uint32(0x1009) << uint8((bit-12)&31)) & mask
	}
	return uint16(prod & 0xFFFF)
}

//ct:strict
//go:noinline
func gfMul13(a, b uint16) uint16 {
	var prod uint32
	a32 := uint32(a)
	b32 := uint32(b)
	for i := range 13 { // ct:public-loop
		sh := uint8(i & 31)
		mask := uint32(0) - ((b32 >> sh) & 1)
		prod ^= (a32 << sh) & mask
	}
	for step := range 12 { // ct:public-loop
		bit := 24 - step
		mask := uint32(0) - ((prod >> uint8(bit&31)) & 1)
		prod ^= (uint32(0x201B) << uint8((bit-13)&31)) & mask
	}
	return uint16(prod & 0xFFFF)
}

// gfMul multiplies a, b in GF(2^m) modulo p.gfPoly in constant time (zero lookup tables, zero DIV).
func gfMul(p Parameters, a, b uint16) uint16 {
	if p.m == 12 {
		return gfMul12(a, b)
	}
	return gfMul13(a, b)
}

//ct:strict
//go:noinline
func gfInv12(a uint16) uint16 {
	res := uint16(1)
	sq := gfMul12(a, a)
	for range 11 { // ct:public-loop
		res = gfMul12(res, sq)
		sq = gfMul12(sq, sq)
	}
	return res
}

//ct:strict
//go:noinline
func gfInv13(a uint16) uint16 {
	res := uint16(1)
	sq := gfMul13(a, a)
	for range 12 { // ct:public-loop
		res = gfMul13(res, sq)
		sq = gfMul13(sq, sq)
	}
	return res
}

// gfInv computes a^(2^m - 2) in GF(2^m) in constant time (0 maps to 0).
func gfInv(p Parameters, a uint16) uint16 {
	if p.m == 12 {
		return gfInv12(a)
	}
	return gfInv13(a)
}

func gfEvalPoly(p Parameters, g []uint16, x uint16) uint16 {
	var acc uint16
	for _, coeff := range slices.Backward(g) {
		acc = gfMul(p, acc, x) ^ coeff
	}
	return acc
}

func reducePolyTerm(p Parameters, prod *[2 * maxT]uint16, base int, c uint16) {
	for _, exp := range p.fPoly {
		if exp > 0 {
			if idx := base + int(exp); idx >= 0 && idx < len(prod) {
				prod[idx] ^= c
			}
		}
	}
	if base >= 0 && base < len(prod) {
		prod[base] ^= gfMul(p, c, p.fPolyConst)
	}
}

func reducePolyHighTerms(p Parameters, prod *[2 * maxT]uint16, t int) {
	hiEnd := 2*t - 1
	if t <= 0 || t > maxT || hiEnd < t || hiEnd > len(prod) {
		return
	}
	hi := prod[t:hiEnd]
	for idx, v := range slices.Backward(hi) {
		reducePolyTerm(p, prod, idx, v)
	}
}

// gfPolyMulModF computes out = a * b mod F(y) in GF(2^m)[y]/(F(y)).
func gfPolyMulModF(p Parameters, out, a, b []uint16) {
	t := p.t
	if t <= 0 || t > maxT || len(a) < t || len(b) < t || len(out) < t {
		return
	}
	a, b = a[:t], b[:t]
	var prod [2 * maxT]uint16
	for i := range t {
		ai := a[i]
		row := prod[i : i+maxT]
		for j := range t {
			row[j] ^= gfMul(p, ai, b[j])
		}
	}
	reducePolyHighTerms(p, &prod, t)
	copy(out[:t], prod[:t])
	clear(prod[:])
}

func initBetaMat(mat []uint16, t int) (full, prevRow, rem []uint16, ok bool) {
	matLen := (t + 1) * t
	if t <= 0 || t > maxT || matLen <= 0 {
		return nil, nil, nil, false
	}
	var okM, ok0, ok1 bool
	full, _, okM = takeU16(mat, matLen)
	if !okM || len(full) == 0 {
		return nil, nil, nil, false
	}
	clear(full)
	full[0] = 1
	_, matTail, ok0 := takeU16(full, t)
	prevRow, rem, ok1 = takeU16(matTail, t)
	return full, prevRow, rem, ok0 && ok1
}

func fillBetaPowers(p Parameters, mat, beta []uint16) ([]uint16, bool) {
	t := p.t
	full, prevRow, rem, ok := initBetaMat(mat, t)
	betaRow, _, okB := takeU16(beta, t)
	if !ok || !okB {
		return nil, false
	}
	copy(prevRow, betaRow)
	for row := 2; row <= t; row++ {
		nextRow, nextRem, okN := takeU16(rem, t)
		if !okN {
			break
		}
		gfPolyMulModF(p, nextRow, prevRow, betaRow)
		prevRow, rem = nextRow, nextRem
	}
	return full, true
}

func pullSysPivot(sys *[maxT][maxT + 1]uint16, col, t int) bool {
	if col < 0 || col >= t || t > maxT {
		return false
	}
	end := t + 1
	colRow := sys[col][col:end]
	for r := col + 1; r < t; r++ {
		need := subtleext.IsZeroU8(subtleext.IsNonZeroU32(uint32(sys[col][col])))
		m16 := subtleext.SelectMaskU16(uint16(need))
		rRow := sys[r][col:end]
		if len(rRow) < len(colRow) {
			return false
		}
		for i := range colRow {
			colRow[i] ^= rRow[i] & m16
		}
	}
	return sys[col][col] != 0
}

func subtractSysPivotRows(p Parameters, sys *[maxT][maxT + 1]uint16, col int) {
	t := p.t
	if col < 0 || col >= t || t > maxT {
		return
	}
	end := t + 1
	colRow := sys[col][col:end]
	for r := range t {
		if r == col {
			continue
		}
		factor := sys[r][col]
		rRow := sys[r][col:end]
		if len(colRow) < len(rRow) {
			return
		}
		for i := range rRow {
			rRow[i] ^= gfMul(p, factor, colRow[i])
		}
	}
}

func eliminateSysColumn(p Parameters, sys *[maxT][maxT + 1]uint16, col int) bool {
	t := p.t
	if col < 0 || col >= t || t > maxT || !pullSysPivot(sys, col, t) {
		return false
	}
	inv := gfInv(p, sys[col][col])
	colRow := sys[col][col : t+1]
	for i := range colRow {
		colRow[i] = gfMul(p, colRow[i], inv)
	}
	subtractSysPivotRows(p, sys, col)
	return true
}

func loadSysFromMat(sys *[maxT][maxT + 1]uint16, mat []uint16, t int) {
	if t <= 0 || t > maxT {
		return
	}
	matRem := mat
	for c := range t + 1 {
		if len(matRem) < t {
			break
		}
		col := matRem[:t]
		matRem = matRem[t:]
		for r := range t {
			sys[r][c] = col[r]
		}
	}
}

// genPolyFromSeed derives a monic degree-t irreducible Goppa polynomial g(y) from t elements in GF(2^m)
// by computing the minimal polynomial of beta in GF(2^m)[y]/(F(y)). Returns false if singular.
func genPolyFromSeed(p Parameters, gOut, beta, mat []uint16) bool {
	t := p.t
	matSlice, ok := fillBetaPowers(p, mat, beta)
	if !ok || t <= 0 || t > maxT || len(gOut) < t+1 {
		return false
	}
	var sys [maxT][maxT + 1]uint16
	loadSysFromMat(&sys, matSlice, t)
	for col := range t {
		if !eliminateSysColumn(p, &sys, col) {
			clear(sys[:])
			return false
		}
	}
	for i := range t {
		gOut[i] = sys[i][t]
	}
	gOut[t] = 1
	clear(sys[:])
	return true
}

func bitReverseM(v uint16, m int) uint16 {
	var r uint16
	for i := range m {
		r = (r << 1) | ((v >> uint8(i&15)) & 1)
	}
	return r
}

func sortU64ComparePass(x []uint64, step int) {
	n := len(x)
	if step <= 0 || step >= n {
		return
	}
	lo, hi := x[:n-step], x[step:n]
	if len(lo) != len(hi) {
		return
	}
	for i := range lo {
		if (i & step) == 0 {
			minmaxU64(&lo[i], &hi[i])
		}
	}
}

func sortU64MergeElem(x []uint64, i, step, q int) {
	idx := i + step
	if idx < 0 || idx >= len(x) {
		return
	}
	a := x[idx]
	for r := q; r > step && r > 0; r >>= 1 {
		if idxR := i + r; idxR >= 0 && idxR < len(x) {
			minmaxU64(&a, &x[idxR])
		}
	}
	x[idx] = a
}

func sortU64MergeLayer(x []uint64, iStart, step, q int) int {
	n := len(x)
	if step <= 0 || q <= step || q >= n || iStart < 0 {
		return iStart
	}
	i := iStart
	for ; i < n-q; i++ {
		if (i & step) == 0 {
			sortU64MergeElem(x, i, step, q)
		}
	}
	return i
}

// uint64Sort implements DJB's O(n log^2 n) constant-time sorting network over x.
func uint64Sort(x []uint64) {
	n := len(x)
	if n < 2 || n > maxQ {
		return
	}
	top := 1
	for top < n-top {
		top += top
	}
	for step := top; step > 0; step >>= 1 {
		if step >= n {
			continue
		}
		sortU64ComparePass(x, step)
		i := 0
		for q := top; q > step; q >>= 1 {
			i = sortU64MergeLayer(x, i, step, q)
		}
	}
}

func minmaxU64(a, b *uint64) {
	va := *a
	vb := *b
	diff := vb - va
	borrow := ((^vb & va) | (^(vb ^ va) & diff)) >> 63
	mask := uint64(0) - borrow
	x := (va ^ vb) & mask
	*a = va ^ x
	*b = vb ^ x
}

func goppaBMDiscrepancy(p Parameters, cSlice, synd []uint16, stepAndL [2]uint32) uint16 {
	step := int(stepAndL[0] & 0xFFFF)
	lVal := stepAndL[1]
	if step >= len(synd) {
		return 0
	}
	d := synd[step]
	for i := 1; i < len(cSlice); i++ {
		if idx := step - i; idx >= 0 && idx < len(synd) {
			le := uint16((1 ^ ((lVal - uint32(i&0xFFFF)) >> 31)) & 1)
			m16 := subtleext.SelectMaskU16(le)
			d ^= gfMul(p, cSlice[i]&m16, synd[idx])
		}
	}
	return d
}

// berlekampMasseyCT computes the degree-<=t Goppa error locator polynomial C(x) in constant time.
func berlekampMasseyCT(p Parameters, cOut, synd []uint16) {
	t := p.t
	if t <= 0 || t > maxT || len(cOut) < t+1 || len(synd) < 2*t {
		return
	}
	synd = synd[:2*t]
	var cPoly, bPoly, tPoly [maxT + 1]uint16
	cs, bs, ts := cPoly[:t+1], bPoly[:t+1], tPoly[:t+1]
	cs[0], bs[0] = 1, 1
	lVal := uint32(0)
	bScalar := uint16(1)

	for step := range 2 * t {
		for i := len(bs) - 1; i >= 1; i-- {
			bs[i] = bs[i-1]
		}
		bs[0] = 0
		d := goppaBMDiscrepancy(p, cs, synd, [2]uint32{uint32(step & 0xFFFF), lVal})
		dNZ := subtleext.IsNonZeroU32(uint32(d))
		le2L := uint8((1 ^ ((uint32(step&0xFFFF) - 2*lVal) >> 31)) & 1)
		upd := dNZ & le2L
		updM16 := subtleext.SelectMaskU16(uint16(upd))
		updM32 := subtleext.SelectMaskU32(uint32(upd))

		copy(ts, cs)
		coef := gfMul(p, d, gfInv(p, bScalar))
		for i := range cs {
			cs[i] ^= gfMul(p, coef, bs[i])
			bs[i] = (ts[i] & updM16) | (bs[i] & ^updM16)
		}
		lVal = ((uint32((step+1)&0xFFFF) - lVal) & updM32) | (lVal & ^updM32)
		bScalar = (d & updM16) | (bScalar & ^updM16)
	}
	copy(cOut[:t+1], cs)
	clear(cPoly[:])
	clear(bPoly[:])
	clear(tPoly[:])
}

// computeControlBits computes the (2*m-1)*(q/2) Benes control bits for permutation pi
// using the pointer-doubling cycle-minimum algorithm and caller workspace buffers (0 allocs).
func computeControlBits(m int, pi []uint16, cbits []byte, work *benesScratch) {
	if m <= 0 || m > maxM {
		return
	}
	q := 1 << uint8(m&15)
	totalBits := (2*m - 1) * (q >> 1)
	totalBytes := totalBits >> 3
	layersAll := work.layers
	if totalBits <= 0 || totalBytes <= 0 || len(pi) < q || len(cbits) < totalBytes || len(layersAll) < totalBits {
		return
	}
	layers := layersAll[:totalBits]
	clear(cbits[:totalBytes])
	clear(layers)
	benesRec(pi[:q], benesFrame{w: int32(m & 0x7FFFFFFF), layerOff: 0, blkOff: 0, blkStep: 1, halfQ: int32((q >> 1) & 0x7FFFFFFF)}, work)
	packBenesLayers(cbits[:totalBytes], layers)
}

func packBenesLayers(cbits, layers []byte) {
	for idx, v := range layers {
		if byteIdx := idx >> 3; byteIdx < len(cbits) {
			cbits[byteIdx] |= (v & 1) << uint8(idx&7)
		}
	}
}

type benesScratch struct {
	layers []uint8
	sortA  []uint64
	inv    []uint16
	step   []uint16
	cmin   []uint16
	nxt    []uint16
	mStack []uint16
}

type benesFrame struct {
	w        int32
	layerOff int32
	blkOff   int32
	blkStep  int32
	halfQ    int32
}

func sortPermInverse(pi, inv []uint16, sa []uint64) {
	for x, pv := range pi {
		if x < len(sa) {
			sa[x] = (uint64(pv) << 16) | uint64(x&0xFFFF)
		}
	}
	uint64Sort(sa)
	for y, sv := range sa {
		if y < len(inv) {
			inv[y] = uint16(sv & 0xFFFF)
		}
	}
}

// initBenesInvStepCT computes inv[y] = pi^-1(y) and step[x] = pi^-1(pi[x^1]^1)
// using constant-time sorting networks with zero secret-indexed memory accesses.
func initBenesInvStepCT(pi, inv, step []uint16, sortA []uint64) {
	n := len(pi)
	if n == 0 || len(inv) < n || len(step) < n || len(sortA) < n {
		return
	}
	sa := sortA[:n]
	sortPermInverse(pi, inv[:n], sa)
	for y := range n {
		if y1 := y ^ 1; y1 < len(inv) {
			key := uint64(inv[y1] ^ 1)
			sa[y] = (key << 16) | uint64(inv[y])
		}
	}
	uint64Sort(sa)
	for x, sv := range sa {
		step[x] = uint16(sv & 0xFFFF)
	}
}

func takeU16(s []uint16, n int) (head, tail []uint16, ok bool) {
	if n < 0 || len(s) < n {
		return nil, nil, false
	}
	return s[:n], s[n:], true
}

// benesDoubleStepCT performs one constant-time pointer-doubling step using sorting networks
// so neither cmin[nxt[x]] nor nxt[nxt[x]] ever indexes memory with secret values.
func benesDoubleStepCT(cmin, nxt []uint16, sortA []uint64) {
	n := len(cmin)
	if n == 0 || len(nxt) < n || len(sortA) < n {
		return
	}
	sa := sortA[:n]
	for x := range n {
		sa[x] = (uint64(nxt[x]) << 16) | uint64(x&0xFFFF)
	}
	uint64Sort(sa)
	for y := range n {
		xOrig := sa[y] & 0xFFFF
		sa[y] = (xOrig << 32) | (uint64(cmin[y]) << 16) | uint64(nxt[y])
	}
	uint64Sort(sa)
	for x, sv := range sa {
		a := cmin[x]
		b := uint16((sv >> 16) & 0xFFFF)
		m16 := subtleext.SelectMaskU16(uint16(((uint32(b) - uint32(a)) >> 31) & 1))
		cmin[x] = (b & m16) | (a & ^m16)
		nxt[x] = uint16(sv & 0xFFFF)
	}
}

type benesCycleBufs struct {
	sortA []uint64
	inv   []uint16
	step  []uint16
	cmin  []uint16
	nxt   []uint16
}

func takeBenesCycleBufs(ws *benesScratch, n int) (b benesCycleBufs, ok bool) {
	var ok1, ok2, ok3, ok4, ok5 bool
	b.sortA, ok1 = takeU64(ws.sortA, n)
	b.inv, _, ok2 = takeU16(ws.inv, n)
	b.step, _, ok3 = takeU16(ws.step, n)
	b.cmin, _, ok4 = takeU16(ws.cmin, n)
	b.nxt, _, ok5 = takeU16(ws.nxt, n)
	return b, ok1 && ok2 && ok3 && ok4 && ok5
}

func benesCycleMins(pi []uint16, w int, ws *benesScratch) ([]uint16, bool) {
	b, ok := takeBenesCycleBufs(ws, len(pi))
	if !ok {
		return nil, false
	}
	cmin, nxt, step := b.cmin, b.nxt, b.step
	initBenesInvStepCT(pi, b.inv, step, b.sortA)
	for x := range cmin {
		if x >= len(nxt) || x >= len(step) {
			break
		}
		cmin[x] = uint16(x & 0xFFFF)
		nxt[x] = step[x]
	}
	for range w {
		benesDoubleStepCT(cmin, nxt, b.sortA)
	}
	return cmin, true
}

// writeBenesLastLayerCT computes the last-layer switch bits via constant-time sorting
// on pi[x], writing layers at purely public offsets j in 0..n/2-1.
func writeBenesLastLayerCT(pi, cmin []uint16, fr benesFrame, ws *benesScratch) {
	n := len(pi)
	sa, ok := takeU64(ws.sortA, n)
	if !ok || len(cmin) < n {
		return
	}
	for x, oi := range pi {
		if x1 := x ^ 1; x1 < len(cmin) && x < len(cmin) && x < len(sa) {
			col := uint8(((uint32(cmin[x1]) - uint32(cmin[x])) >> 31) & 1)
			bit := (uint8(oi&1) ^ col) & 1
			sa[x] = (uint64(oi) << 1) | uint64(bit)
		}
	}
	uint64Sort(sa)
	lastLayer := int(fr.layerOff+2*fr.w-2) * int(fr.halfQ)
	blkOff, blkStep := int(fr.blkOff), int(fr.blkStep)
	for j := range n >> 1 {
		if j2 := j << 1; j2 < len(sa) {
			setLayerBit(ws.layers, lastLayer+blkOff+j*blkStep, uint8(sa[j2]&1))
		}
	}
}

func splitBenesHalves(mStack []uint16, n int) (m0, m1 []uint16, ok bool) {
	halfN := n >> 1
	_, msTail, ok1 := takeU16(mStack, n)
	m0, msRem, ok2 := takeU16(msTail, halfN)
	m1, _, ok3 := takeU16(msRem, halfN)
	if !ok1 || !ok2 || !ok3 {
		return nil, nil, false
	}
	return m0, m1, true
}

type benesFirstOut struct {
	layers []byte
	m0     []uint16
	m1     []uint16
	fr     benesFrame
}

func setLayerBit(layers []byte, idx int, bit uint8) {
	if idx >= 0 && idx < len(layers) {
		layers[idx] = bit
	}
}

func readU16Pair(s []uint16, idx int) (a, b uint16, ok bool) {
	if idx < 0 || idx >= len(s) {
		return 0, 0, false
	}
	rem := s[idx:]
	if len(rem) < 2 {
		return 0, 0, false
	}
	return rem[0], rem[1], true
}

func (o benesFirstOut) writePair(k int, pi, cmin []uint16) {
	m0, m1 := o.m0, o.m1
	k2 := k << 1
	c0, c1, okC := readU16Pair(cmin, k2)
	p0, p1, okP := readU16Pair(pi, k2)
	if !okC || !okP || k < 0 || k >= len(m0) || k >= len(m1) {
		return
	}
	fBit := uint8(((uint32(c1) - uint32(c0)) >> 31) & 1)
	setLayerBit(o.layers, int(o.fr.layerOff)*int(o.fr.halfQ)+int(o.fr.blkOff)+k*int(o.fr.blkStep), fBit)
	diff := (p0 ^ p1) & subtleext.SelectMaskU16(uint16(fBit))
	m0[k] = (p0 ^ diff) >> 1
	m1[k] = (p1 ^ diff) >> 1
}

func writeBenesFirstLayer(pi, cmin []uint16, fr benesFrame, ws *benesScratch) ([]uint16, []uint16) {
	m0, m1, ok := splitBenesHalves(ws.mStack, len(pi))
	if !ok {
		return nil, nil
	}
	out := benesFirstOut{layers: ws.layers, m0: m0, m1: m1, fr: fr}
	for k := range m0 {
		out.writePair(k, pi, cmin)
	}
	return m0, m1
}

func benesSplitSubPerms(pi, cmin []uint16, fr benesFrame, ws *benesScratch) (m0, m1 []uint16, ok bool) {
	n := len(pi)
	if len(ws.mStack) < 2*n || n < 2 {
		return nil, nil, false
	}
	m0, m1 = writeBenesFirstLayer(pi, cmin, fr, ws)
	writeBenesLastLayerCT(pi, cmin, fr, ws)
	return m0, m1, true
}

func benesRec(pi []uint16, fr benesFrame, ws *benesScratch) {
	w := int(fr.w)
	if w <= 0 || w > maxM {
		return
	}
	n := 1 << uint8(w&15)
	if len(pi) < n {
		return
	}
	pi = pi[:n]
	if w == 1 {
		if idx := int(fr.layerOff)*int(fr.halfQ) + int(fr.blkOff); idx >= 0 && idx < len(ws.layers) {
			ws.layers[idx] = uint8(pi[0] & 1)
		}
		return
	}
	cmin, ok := benesCycleMins(pi, w, ws)
	if !ok {
		return
	}
	m0, m1, ok := benesSplitSubPerms(pi, cmin, fr, ws)
	if !ok {
		return
	}
	benesRec(m0, benesFrame{w: fr.w - 1, layerOff: fr.layerOff + 1, blkOff: fr.blkOff, blkStep: fr.blkStep * 2, halfQ: fr.halfQ}, ws)
	benesRec(m1, benesFrame{w: fr.w - 1, layerOff: fr.layerOff + 1, blkOff: fr.blkOff + fr.blkStep, blkStep: fr.blkStep * 2, halfQ: fr.halfQ}, ws)
}

func applyBenesLayer(arr []uint16, cbits []byte, bitBase, stride int) {
	q := len(arr)
	for b := 0; b < q; b += 2 * stride {
		for j := range stride {
			bitIdx := bitBase + (b >> 1) + j
			byteIdx := bitIdx >> 3
			i0 := b + j
			i1 := i0 + stride
			if byteIdx >= 0 && byteIdx < len(cbits) && i0 >= 0 && i0 < len(arr) && i1 >= 0 && i1 < len(arr) {
				bit := (cbits[byteIdx] >> uint8(bitIdx&7)) & 1
				mask := subtleext.SelectMaskU16(uint16(bit))
				diff := (arr[i0] ^ arr[i1]) & mask
				arr[i0] ^= diff
				arr[i1] ^= diff
			}
		}
	}
}

// applyBenes applies the (2*m-1)-layer Benes network specified by cbits to arr[0..q-1] in constant time.
func applyBenes(m int, arr []uint16, cbits []byte) {
	if m <= 0 || m > maxM {
		return
	}
	q := 1 << uint8(m&15)
	if len(arr) < q {
		return
	}
	arr = arr[:q]
	halfQ := q >> 1
	for layer := range 2*m - 1 {
		d := layer
		if layer >= m {
			d = 2*m - 2 - layer
		}
		applyBenesLayer(arr, cbits, layer*halfQ, 1<<uint8(d&15))
	}
}
