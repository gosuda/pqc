package mayo

import "gosuda.org/pqc/exp/internal/subtleext"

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

func packNibbles(elems []byte) ([]byte, bool) {
	out := make([]byte, mayoNibbleByteLen(len(elems)))
	if !mayoPackNibblesVerified(elems, out) {
		clearBytes(out)
		return nil, false
	}
	return out, true
}

func unpackNibbles(raw []byte, n int) ([]byte, bool) {
	if n < 0 {
		return nil, false
	}
	out := make([]byte, n)
	if !mayoUnpackNibblesVerified(raw, n, out) {
		clearBytes(out)
		return nil, false
	}
	return out, true
}

func mulAddGF16(dst, src []byte, scalar byte) {
	for eq := range dst {
		dst[eq] ^= gf16Mul(src[eq], scalar)
	}
}

func shiftStepModF(buf []byte, tail [4]byte) {
	m := len(buf)
	top := buf[m-1]
	copy(buf[1:], buf[:m-1])
	buf[0] = 0
	for d := range 4 {
		buf[d] ^= gf16Mul(top, tail[d])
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

func (b *lBuilder) accumPair(i, j int) bool {
	v, o, m := b.p.v(), b.p.o, b.p.m
	p1Idx, ok := mayoUpperIdxVerified(v, i, j)
	if !ok {
		return false
	}
	p1Slice := b.p1[p1Idx*m : (p1Idx+1)*m]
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
	return true
}

// computeLAndP3 derives L = (P1 + P1^T)*O + P2 (v*o*m) and P3 = Upper(O^T*(P1*O + P2)).
func computeLAndP3(p Parameters, p1, p2, oil []byte) (lMat, p3 []byte, ok bool) {
	v, o, m := p.v(), p.o, p.m
	temp := make([]byte, v*o*m)
	defer clearBytes(temp)
	lMat = make([]byte, v*o*m)
	copy(temp, p2)
	copy(lMat, p2)

	b := lBuilder{p: p, p1: p1, oil: oil, temp: temp, lMat: lMat}
	for i := range v {
		for j := i; j < v; j++ {
			if !b.accumPair(i, j) {
				clearBytes(lMat)
				return nil, nil, false
			}
		}
	}
	p3 = make([]byte, p.p3Elems())
	for a := range o {
		for col := a; col < o; col++ {
			p3Idx, okIdx := mayoUpperIdxVerified(o, a, col)
			if !okIdx {
				clearBytes(lMat)
				clearBytes(p3)
				return nil, nil, false
			}
			p3Slice := p3[p3Idx*m : (p3Idx+1)*m]
			accumP3Entry(p, p3Slice, temp, p3EntryArgs{oil: oil, a: a, b: col})
		}
	}
	return lMat, p3, true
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

func evalUpperQuad(dim, m int, mat, vec []byte) ([]byte, bool) {
	out := make([]byte, m)
	for i := range dim {
		for j := i; j < dim; j++ {
			idx, ok := mayoUpperIdxVerified(dim, i, j)
			if !ok {
				return nil, false
			}
			base := idx * m
			mulAddGF16(out, mat[base:base+m], gf16Mul(vec[i], vec[j]))
		}
	}
	return out, true
}

func (pk *PublicKey) evalBaseQuadratic(s []byte) ([]byte, bool) {
	v, o, m := pk.params.v(), pk.params.o, pk.params.m
	sv, so := s[:v], s[v:]
	out, ok := evalUpperQuad(v, m, pk.p1, sv)
	if !ok {
		return nil, false
	}
	for i := range v {
		for j := range o {
			base := (i*o + j) * m
			mulAddGF16(out, pk.p2[base:base+m], gf16Mul(sv[i], so[j]))
		}
	}
	p3Part, okP3 := evalUpperQuad(o, m, pk.p3, so)
	if !okP3 {
		return nil, false
	}
	for eq := range m {
		out[eq] ^= p3Part[eq]
	}
	return out, true
}

func (pk *PublicKey) evalBasePolar(u, w []byte) ([]byte, bool) {
	sum := make([]byte, pk.params.n)
	for i := range sum {
		sum[i] = u[i] ^ w[i]
	}
	out, ok1 := pk.evalBaseQuadratic(sum)
	pu, ok2 := pk.evalBaseQuadratic(u)
	pw, ok3 := pk.evalBaseQuadratic(w)
	if !ok1 || !ok2 || !ok3 {
		return nil, false
	}
	for eq := range out {
		out[eq] ^= pu[eq] ^ pw[eq]
	}
	return out, true
}

func (pk *PublicKey) evalWhippedPair(i, j int, si, sAll []byte) ([]byte, bool) {
	if i == j {
		return pk.evalBaseQuadratic(si)
	}
	loJ, hiJ, okJ := mayoMatrixRowBounds(pk.params.k, pk.params.n, j)
	if !okJ {
		return nil, false
	}
	return pk.evalBasePolar(si, sAll[loJ:hiJ])
}

func (pk *PublicKey) evalWhippedMap(sAll []byte) ([]byte, bool) {
	p := pk.params
	termLimit, ok := mayoWhippedTermCount(p.k)
	if !ok {
		return nil, false
	}
	out := make([]byte, p.m)
	ell := 0
	for i := range p.k {
		loI, hiI, okI := mayoMatrixRowBounds(p.k, p.n, i)
		if !okI {
			return nil, false
		}
		si := sAll[loI:hiI]
		for j := i; j < p.k && ell < termLimit; j++ {
			term, okTerm := pk.evalWhippedPair(i, j, si, sAll)
			if !okTerm {
				return nil, false
			}
			addShiftedModF(p, out, term, ell)
			ell++
		}
	}
	return out, true
}

type linSys struct {
	m      int
	cols   int
	stride int
	aug    []byte
}

func newLinSys(m, cols int, aMat, rhs []byte) (*linSys, bool) {
	stride, augLen, ok := mayoLinSysLayout(m, cols)
	if !ok {
		return nil, false
	}
	aug := make([]byte, augLen)
	for r := range m {
		lo, hi, okR := mayoMatrixRowBounds(m, cols, r)
		if !okR {
			clearBytes(aug)
			return nil, false
		}
		copy(aug[r*stride:r*stride+cols], aMat[lo:hi])
		aug[r*stride+cols] = rhs[r]
	}
	return &linSys{m: m, cols: cols, stride: stride, aug: aug}, true
}

// findPivot loads row curRow into pivBuf[col:stride] and, if pivBuf[col] == 0,
// XORs the first row r > curRow with aug[r, col] != 0 into pivBuf in constant time.
// Returns 1 iff a valid non-zero pivot was obtained (and curRow < m), else 0.
func (ls *linSys) findPivot(curRow uint16, col int, needPivotMask byte, pivBuf []byte) uint8 {
	for c := col; c < ls.stride; c++ {
		pivBuf[c] = 0
	}
	curRowU8 := uint8(curRow) //nolint:gosec // curRow <= m <= 142
	for r := range ls.m {
		mCur := subtleext.EqMaskU8(uint8(r), curRowU8)
		rowSlice := ls.aug[r*ls.stride : (r+1)*ls.stride]
		for c := col; c < ls.stride; c++ {
			pivBuf[c] ^= rowSlice[c] & mCur
		}
	}
	for r := range ls.m {
		gtCur := subtleext.SelectMaskU8(uint8((curRow - uint16(r)) >> 15))
		pivZero := subtleext.SelectMaskU8(subtleext.IsZeroU8(pivBuf[col]))
		rowSlice := ls.aug[r*ls.stride : (r+1)*ls.stride]
		rowNZ := subtleext.SelectMaskU8(rowSlice[col])
		takeMask := needPivotMask & gtCur & pivZero & rowNZ
		for c := col; c < ls.stride; c++ {
			pivBuf[c] ^= rowSlice[c] & takeMask
		}
	}
	return subtleext.IsNonZeroU8(pivBuf[col]) & (needPivotMask & 1)
}

func (ls *linSys) normalizePivot(col int, pivBuf []byte) {
	invPiv := gf16Inv(pivBuf[col])
	for c := col; c < ls.stride; c++ {
		pivBuf[c] = gf16Mul(pivBuf[c], invPiv)
	}
}

func (ls *linSys) eliminate(curRow uint16, col int, hasPivotMask byte, pivBuf []byte) {
	curRowU8 := uint8(curRow) //nolint:gosec // curRow <= m <= 142
	for r := range ls.m {
		mCur := subtleext.EqMaskU8(uint8(r), curRowU8)
		writeCur := mCur & hasPivotMask
		elimMask := (^mCur) & hasPivotMask
		keepCur := ^writeCur
		rowSlice := ls.aug[r*ls.stride : (r+1)*ls.stride]
		f := rowSlice[col] & elimMask
		for c := col; c < ls.stride; c++ {
			eliminated := rowSlice[c] ^ gf16Mul(f, pivBuf[c])
			rowSlice[c] = (eliminated & keepCur) | (pivBuf[c] & writeCur)
		}
	}
}

func (ls *linSys) extractSolution(pivCols []uint16, isPivot, freeVals []byte) []byte {
	x := make([]byte, ls.cols)
	for c := range ls.cols {
		freeMask := ^isPivot[c]
		x[c] = (freeVals[c] & 0x0F) & freeMask
	}
	for r := range ls.m {
		rowSlice := ls.aug[r*ls.stride : (r+1)*ls.stride]
		val := rowSlice[ls.cols]
		for c := range ls.cols {
			freeMask := ^isPivot[c]
			val ^= gf16Mul(rowSlice[c], x[c]) & freeMask
		}
		pr := pivCols[r]
		for c := range ls.cols {
			eq := subtleext.EqMaskU16(uint16(c), pr)
			x[c] = subtleext.SelectU8(uint8(eq&0xFF), val, x[c])
		}
	}
	return x
}

// solveUnderdetermined solves A * x = rhs over GF(16) where A is m x cols (cols >= m)
// using constant-time masked RREF preserving exact first-valid-pivot semantics.
func solveUnderdetermined(ls *linSys, freeVals []byte) ([]byte, bool) {
	if ls == nil || ls.m == 0 || ls.cols == 0 {
		return nil, false
	}
	defer clearBytes(ls.aug)
	pivCols := make([]uint16, ls.m)
	isPivot := make([]byte, ls.cols)
	pivBuf := make([]byte, ls.stride)
	defer subtleext.ClearU16(pivCols)
	defer clearBytes(isPivot)
	defer clearBytes(pivBuf)

	curRow := uint16(0)
	mU8 := uint8(ls.m) //nolint:gosec // m <= 142
	for col := range ls.cols {
		needPivotMask := subtleext.SelectMaskU8(uint8(curRow&0xFF) ^ mU8)
		hasPivot := ls.findPivot(curRow, col, needPivotMask, pivBuf)
		hasPivotMask := subtleext.SelectMaskU8(hasPivot)
		ls.normalizePivot(col, pivBuf)
		ls.eliminate(curRow, col, hasPivotMask, pivBuf)

		isPivot[col] = hasPivotMask
		curRowU8 := uint8(curRow & 0xFF)
		colU16 := uint16(col)
		for r := range ls.m {
			mCur := subtleext.EqMaskU8(uint8(r), curRowU8)
			pivCols[r] = subtleext.SelectU16(uint16(mCur&hasPivotMask), colU16, pivCols[r])
		}
		curRow += uint16(hasPivot)
	}
	okMask := subtleext.EqMaskU16(curRow, uint16(ls.m))            //nolint:gosec // m <= 142
	if !subtleext.DeclassifyBool(okMask != 0, "mayo-rank-retry") { // pqc:declassify=mayo_uov_rank_retry_msg_independent
		return nil, false
	}
	return ls.extractSolution(pivCols, isPivot, freeVals), true
}

func evalVinegarPair(p Parameters, p1, vi, vj []byte) ([]byte, bool) {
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
			idx, ok := mayoUpperIdxVerified(v, a, b)
			if !ok {
				clearBytes(out)
				return nil, false
			}
			base := idx * m
			mulAddGF16(out, p1[base:base+m], c)
		}
	}
	return out, true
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
