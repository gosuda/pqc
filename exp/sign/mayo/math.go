package mayo

// Constant-time GF(16) multiplication mod x^4 + x + 1 (0x13).
func gf16Mul(a, b byte) byte {
	var res byte
	x, y := a&0x0F, b&0x0F
	for range 4 {
		mask := byte(0) - (y & 1)
		res ^= x & mask
		hi := byte(0) - ((x >> 3) & 1)
		x = ((x << 1) ^ (0x03 & hi)) & 0x0F
		y >>= 1
	}
	return res & 0x0F
}

func gf16Inv(a byte) byte {
	sq := gf16Mul(a, a)
	p4 := gf16Mul(sq, sq)
	p8 := gf16Mul(p4, p4)
	return gf16Mul(gf16Mul(sq, p4), p8)
}

func packNibbles(elems []byte) []byte {
	out := make([]byte, (len(elems)+1)/2)
	for i, e := range elems {
		if i%2 == 0 {
			out[i/2] |= e & 0x0F
		} else {
			out[i/2] |= (e & 0x0F) << 4
		}
	}
	return out
}

func unpackNibbles(raw []byte, n int) []byte {
	out := make([]byte, n)
	for i := range n {
		if i%2 == 0 {
			out[i] = raw[i/2] & 0x0F
		} else {
			out[i] = (raw[i/2] >> 4) & 0x0F
		}
	}
	return out
}

func upperIdx(dim, i, j int) int { return i*dim - i*(i-1)/2 + (j - i) }

func mulAddGF16(dst, src []byte, scalar byte) {
	if scalar == 0 {
		return
	}
	for eq := range dst {
		dst[eq] ^= gf16Mul(src[eq], scalar)
	}
}

func shiftStepModF(buf []byte, tail [4]byte) {
	m := len(buf)
	top := buf[m-1]
	copy(buf[1:], buf[:m-1])
	buf[0] = 0
	if top == 0 {
		return
	}
	for d := range 4 {
		if tail[d] != 0 {
			buf[d] ^= gf16Mul(top, tail[d])
		}
	}
}

// addShiftedModF multiplies polynomial vec in GF(16)[z]/(f(z)) by z^shift and XORs into dst.
func addShiftedModF(p Parameters, dst, vec []byte, shift int) {
	buf := make([]byte, p.m)
	defer clearBytes(buf)
	copy(buf, vec)
	for range shift {
		shiftStepModF(buf, p.tail)
	}
	for i := range p.m {
		dst[i] ^= buf[i]
	}
}

type lBuilder struct {
	p    Parameters
	p1   []byte
	oil  []byte
	temp []byte
	lMat []byte
}

func (b *lBuilder) accumPair(i, j int) {
	v, o, m := b.p.v(), b.p.o, b.p.m
	p1Slice := b.p1[upperIdx(v, i, j)*m : (upperIdx(v, i, j)+1)*m]
	for col := range o {
		dstI := (i*o + col) * m
		ojc := b.oil[j*o+col]
		mulAddGF16(b.temp[dstI:dstI+m], p1Slice, ojc)
		if j > i {
			mulAddGF16(b.lMat[dstI:dstI+m], p1Slice, ojc)
			dstJ := (j*o + col) * m
			mulAddGF16(b.lMat[dstJ:dstJ+m], p1Slice, b.oil[i*o+col])
		}
	}
}

// computeLAndP3 derives L = (P1 + P1^T)*O + P2 (v*o*m) and P3 = Upper(O^T*(P1*O + P2)).
func computeLAndP3(p Parameters, p1, p2, oil []byte) (lMat, p3 []byte) {
	v, o, m := p.v(), p.o, p.m
	temp := make([]byte, v*o*m)
	lMat = make([]byte, v*o*m)
	copy(temp, p2)
	copy(lMat, p2)

	b := lBuilder{p: p, p1: p1, oil: oil, temp: temp, lMat: lMat}
	for i := range v {
		for j := i; j < v; j++ {
			b.accumPair(i, j)
		}
	}
	p3 = make([]byte, p.p3Elems())
	for a := range o {
		for col := a; col < o; col++ {
			p3Slice := p3[upperIdx(o, a, col)*m : (upperIdx(o, a, col)+1)*m]
			accumP3Entry(p, p3Slice, temp, p3EntryArgs{oil: oil, a: a, b: col})
		}
	}
	clearBytes(temp)
	return lMat, p3
}

type p3EntryArgs struct {
	oil []byte
	a   int
	b   int
}

func accumP3Entry(p Parameters, dst, temp []byte, args p3EntryArgs) {
	v, o, m := p.v(), p.o, p.m
	for i := range v {
		tB := (i*o + args.b) * m
		mulAddGF16(dst, temp[tB:tB+m], args.oil[i*o+args.a])
		if args.b > args.a {
			tA := (i*o + args.a) * m
			mulAddGF16(dst, temp[tA:tA+m], args.oil[i*o+args.b])
		}
	}
}

func evalUpperQuad(dim, m int, mat, vec []byte) []byte {
	out := make([]byte, m)
	for i := range dim {
		if vec[i] == 0 {
			continue
		}
		for j := i; j < dim; j++ {
			base := upperIdx(dim, i, j) * m
			mulAddGF16(out, mat[base:base+m], gf16Mul(vec[i], vec[j]))
		}
	}
	return out
}

func (pk *PublicKey) evalBaseQuadratic(s []byte) []byte {
	v, o, m := pk.params.v(), pk.params.o, pk.params.m
	sv, so := s[:v], s[v:]
	out := evalUpperQuad(v, m, pk.p1, sv)
	for i := range v {
		if sv[i] == 0 {
			continue
		}
		for j := range o {
			base := (i*o + j) * m
			mulAddGF16(out, pk.p2[base:base+m], gf16Mul(sv[i], so[j]))
		}
	}
	p3Part := evalUpperQuad(o, m, pk.p3, so)
	for eq := range m {
		out[eq] ^= p3Part[eq]
	}
	return out
}

func (pk *PublicKey) evalBasePolar(u, w []byte) []byte {
	sum := make([]byte, pk.params.n)
	for i := range sum {
		sum[i] = u[i] ^ w[i]
	}
	out := pk.evalBaseQuadratic(sum)
	pu := pk.evalBaseQuadratic(u)
	pw := pk.evalBaseQuadratic(w)
	for eq := range out {
		out[eq] ^= pu[eq] ^ pw[eq]
	}
	return out
}

func (pk *PublicKey) evalWhippedMap(sAll []byte) []byte {
	p := pk.params
	out := make([]byte, p.m)
	ell := 0
	for i := range p.k {
		si := sAll[i*p.n : (i+1)*p.n]
		for j := i; j < p.k; j++ {
			var term []byte
			if i == j {
				term = pk.evalBaseQuadratic(si)
			} else {
				sj := sAll[j*p.n : (j+1)*p.n]
				term = pk.evalBasePolar(si, sj)
			}
			addShiftedModF(p, out, term, ell)
			ell++
		}
	}
	return out
}

type linSys struct {
	m      int
	cols   int
	stride int
	aug    []byte
}

func newLinSys(m, cols int, aMat, rhs []byte) *linSys {
	stride := cols + 1
	aug := make([]byte, m*stride)
	for r := range m {
		copy(aug[r*stride:r*stride+cols], aMat[r*cols:(r+1)*cols])
		aug[r*stride+cols] = rhs[r]
	}
	return &linSys{m: m, cols: cols, stride: stride, aug: aug}
}

func (ls *linSys) findPivot(startRow, col int) int {
	for r := startRow; r < ls.m; r++ {
		if ls.aug[r*ls.stride+col] != 0 {
			return r
		}
	}
	return -1
}

func (ls *linSys) normalizePivot(row, found, col int) {
	if found != row {
		for c := col; c < ls.stride; c++ {
			ls.aug[row*ls.stride+c], ls.aug[found*ls.stride+c] = ls.aug[found*ls.stride+c], ls.aug[row*ls.stride+c]
		}
	}
	invPiv := gf16Inv(ls.aug[row*ls.stride+col])
	for c := col; c < ls.stride; c++ {
		ls.aug[row*ls.stride+c] = gf16Mul(ls.aug[row*ls.stride+c], invPiv)
	}
}

func (ls *linSys) eliminate(pivRow, col int) {
	src := ls.aug[pivRow*ls.stride : (pivRow+1)*ls.stride]
	for r := range ls.m {
		if r == pivRow {
			continue
		}
		f := ls.aug[r*ls.stride+col]
		if f == 0 {
			continue
		}
		dst := ls.aug[r*ls.stride : (r+1)*ls.stride]
		for c := col; c < ls.stride; c++ {
			dst[c] ^= gf16Mul(f, src[c])
		}
	}
}

func (ls *linSys) extractSolution(pivCols []int32, isPivot []bool, freeVals []byte) []byte {
	x := make([]byte, ls.cols)
	for c := range ls.cols {
		if !isPivot[c] {
			x[c] = freeVals[c] & 0x0F
		}
	}
	for r := range ls.m {
		val := ls.aug[r*ls.stride+ls.cols]
		for c := range ls.cols {
			if !isPivot[c] && ls.aug[r*ls.stride+c] != 0 {
				val ^= gf16Mul(ls.aug[r*ls.stride+c], x[c])
			}
		}
		x[pivCols[r]] = val
	}
	return x
}

// solveUnderdetermined solves A * x = rhs over GF(16) where A is m x cols (cols >= m).
func solveUnderdetermined(ls *linSys, freeVals []byte) ([]byte, bool) {
	defer clearBytes(ls.aug)
	pivCols := make([]int32, ls.m)
	isPivot := make([]bool, ls.cols)
	row := 0
	for col := 0; col < ls.cols && row < ls.m; col++ {
		found := ls.findPivot(row, col)
		if found < 0 {
			continue
		}
		ls.normalizePivot(row, found, col)
		ls.eliminate(row, col)
		pivCols[row] = int32(col)
		isPivot[col] = true
		row++
	}
	if row < ls.m {
		return nil, false
	}
	return ls.extractSolution(pivCols, isPivot, freeVals), true
}

func evalVinegarPair(p Parameters, p1, vi, vj []byte) []byte {
	v, m := p.v(), p.m
	diag := &vi[0] == &vj[0]
	out := make([]byte, m)
	for a := range v {
		for b := a; b < v; b++ {
			var c byte
			if diag {
				c = gf16Mul(vi[a], vi[b])
			} else if a != b {
				c = gf16Mul(vi[a], vj[b]) ^ gf16Mul(vj[a], vi[b])
			}
			base := upperIdx(v, a, b) * m
			mulAddGF16(out, p1[base:base+m], c)
		}
	}
	return out
}

type colShiftTarget struct {
	p         Parameters
	aMat      []byte
	totalCols int
}

func (ct colShiftTarget) addBlock(colOff int, block []byte, shift int) {
	m, o := ct.p.m, ct.p.o
	colVec := make([]byte, m)
	defer clearBytes(colVec)
	for c := range o {
		clear(colVec)
		addShiftedModF(ct.p, colVec, block[c*m:(c+1)*m], shift)
		for eq := range m {
			ct.aMat[eq*ct.totalCols+colOff+c] ^= colVec[eq]
		}
	}
}
