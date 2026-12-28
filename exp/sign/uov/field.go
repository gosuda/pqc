package uov

import "gosuda.org/pqc/exp/internal/subtleext"

// Constant-time GF(256) multiplication mod x^8 + x^4 + x^3 + x + 1 (0x11B).
func gf256Mul(a, b byte) byte {
	var res byte
	x, y := a, b
	for range 8 {
		mask := byte(0) - (y & 1)
		res ^= x & mask
		hi := byte(0) - (x >> 7)
		x = (x << 1) ^ (0x1B & hi)
		y >>= 1
	}
	return res
}

func gf256Inv(a byte) byte {
	// a^(254) = a^(2+4+8+16+32+64+128)
	res := byte(1)
	sq := a
	for range 7 {
		sq = gf256Mul(sq, sq)
		res = gf256Mul(res, sq)
	}
	return res
}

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
	// a^(14) = a^(2+4+8)
	sq := gf16Mul(a, a)
	p4 := gf16Mul(sq, sq)
	p8 := gf16Mul(p4, p4)
	return gf16Mul(gf16Mul(sq, p4), p8)
}

func (p Parameters) mul(a, b byte) byte {
	if p.gf16 {
		return gf16Mul(a, b)
	}
	return gf256Mul(a, b)
}

func (p Parameters) inv(a byte) byte {
	if p.gf16 {
		return gf16Inv(a)
	}
	return gf256Inv(a)
}

func packFieldVec(gf16 bool, elems []byte) ([]byte, bool) {
	need, ok := uovPackBytesCore(gf16, len(elems))
	if !ok {
		return nil, false
	}
	out := make([]byte, need)
	if !uovPackFieldVecVerified(gf16, elems, out) {
		clearBytes(out)
		return nil, false
	}
	return out, true
}

func unpackFieldVec(gf16 bool, raw []byte, n int) ([]byte, bool) {
	if n < 0 {
		return nil, false
	}
	out := make([]byte, n)
	if !uovUnpackFieldVecVerified(gf16, raw, n, out) {
		clearBytes(out)
		return nil, false
	}
	return out, true
}

type f2Builder struct {
	p    Parameters
	p1   []byte
	oil  []byte
	temp []byte
	f2   []byte
}

func (b *f2Builder) accumPair(i, k int) bool {
	v, m := b.p.v, b.p.m
	lo, hi, ok := uovQuadMapSliceBounds(v, m, i, k)
	if !ok {
		return false
	}
	p1Slice := b.p1[lo:hi]
	for j := range m {
		dstI := (i*m + j) * m
		okj := b.oil[k*m+j]
		mulAddSlice(b.p, b.temp[dstI:dstI+m], p1Slice, okj)
		if k > i {
			mulAddSlice(b.p, b.f2[dstI:dstI+m], p1Slice, okj)
			dstK := (k*m + j) * m
			mulAddSlice(b.p, b.f2[dstK:dstK+m], p1Slice, b.oil[i*m+j])
		}
	}
	return true
}

type p3EntryArgs struct {
	oil []byte
	a   int
	b   int
}

func accumP3Entry(p Parameters, dst, temp []byte, args p3EntryArgs) {
	v, m := p.v, p.m
	for i := range v {
		tB := (i*m + args.b) * m
		mulAddSlice(p, dst, temp[tB:tB+m], args.oil[i*m+args.a])
		if args.b > args.a {
			tA := (i*m + args.a) * m
			mulAddSlice(p, dst, temp[tA:tA+m], args.oil[i*m+args.b])
		}
	}
}

// computeF2AndP3 derives F2 = (P1 + P1^T)*O + P2 (v*m*m) and P3 = Upper(O^T*(P1*O + P2)).
func computeF2AndP3(p Parameters, p1, p2, oil []byte) (f2, p3 []byte, ok bool) {
	v, m := p.v, p.m
	temp := make([]byte, v*m*m)
	defer clearBytes(temp)
	f2 = make([]byte, v*m*m)
	copy(temp, p2)
	copy(f2, p2)

	b := f2Builder{p: p, p1: p1, oil: oil, temp: temp, f2: f2}
	for i := range v {
		for k := i; k < v; k++ {
			if !b.accumPair(i, k) {
				clearBytes(f2)
				return nil, nil, false
			}
		}
	}

	p3 = make([]byte, p.p3Elems())
	for a := range m {
		for col := a; col < m; col++ {
			lo, hi, okB := uovQuadMapSliceBounds(m, m, a, col)
			if !okB {
				clearBytes(f2)
				clearBytes(p3)
				return nil, nil, false
			}
			p3Slice := p3[lo:hi]
			accumP3Entry(p, p3Slice, temp, p3EntryArgs{oil: oil, a: a, b: col})
		}
	}
	return f2, p3, true
}

func mulAddSlice(p Parameters, dst, src []byte, scalar byte) {
	for eq := range dst {
		dst[eq] ^= p.mul(src[eq], scalar)
	}
}

func evalUpperQuad(p Parameters, dim int, mat, vec []byte) ([]byte, bool) {
	m := p.m
	out := make([]byte, m)
	for i := range dim {
		for j := i; j < dim; j++ {
			lo, hi, ok := uovQuadMapSliceBounds(dim, m, i, j)
			if !ok {
				return nil, false
			}
			mulAddSlice(p, out, mat[lo:hi], p.mul(vec[i], vec[j]))
		}
	}
	return out, true
}

func evalP1Only(p Parameters, p1, vVec []byte) ([]byte, bool) {
	return evalUpperQuad(p, p.v, p1, vVec)
}

// solveLinearSystem solves mat * y = rhs (m x m) over GF(q) via full-m-column
// constant-time masked Gaussian elimination.
func solveLinearSystem(p Parameters, mat []byte, rhs []byte) (sol []byte, fullRank, ok bool) {
	m := p.m
	stride, augLen, okL := uovLinSysLayout(m)
	if !okL {
		return nil, false, false
	}
	aug := make([]byte, augLen)
	for r := range m {
		copy(aug[r*stride:r*stride+m], mat[r*m:(r+1)*m])
		aug[r*stride+m] = rhs[r]
	}
	defer clearBytes(aug)

	okMask := uint8(1)
	for col := range m {
		okMask &= pivotRow(p, aug, m, col)
		eliminateCol(p, aug, m, col)
	}
	if !subtleext.DeclassifyBool(okMask != 0, "uov-rank-retry") { // pqc:declassify=mayo_uov_rank_retry_msg_independent
		return nil, false, true
	}
	y := make([]byte, m)
	for r := range m {
		y[r] = aug[r*stride+m]
	}
	return y, true, true
}

func pivotRow(p Parameters, aug []byte, m, col int) uint8 {
	stride := m + 1
	pivSlice := aug[col*stride : (col+1)*stride]
	for r := col + 1; r < m; r++ {
		need := subtleext.IsZeroU8(pivSlice[col])
		has := subtleext.IsNonZeroU8(aug[r*stride+col])
		mask := subtleext.SelectMaskU8(need & has)
		row := aug[r*stride : (r+1)*stride]
		for c := col; c < stride; c++ {
			pivSlice[c] ^= row[c] & mask
		}
	}
	piv := pivSlice[col]
	pivOK := subtleext.IsNonZeroU8(piv)
	invPiv := p.inv(piv)
	for c := col; c < stride; c++ {
		pivSlice[c] = p.mul(pivSlice[c], invPiv)
	}
	return pivOK
}

func eliminateCol(p Parameters, aug []byte, m, col int) {
	stride := m + 1
	pivRow := aug[col*stride : (col+1)*stride]
	for r := range m {
		if r == col {
			continue
		}
		f := aug[r*stride+col]
		row := aug[r*stride : (r+1)*stride]
		for c := col; c < stride; c++ {
			row[c] ^= p.mul(f, pivRow[c])
		}
	}
}
