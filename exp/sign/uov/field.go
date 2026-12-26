package uov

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

func packFieldVec(gf16 bool, elems []byte) []byte {
	if !gf16 {
		return append([]byte(nil), elems...)
	}
	out := make([]byte, (len(elems)+1)/2)
	for i := range elems {
		if i%2 == 0 {
			out[i/2] |= elems[i] & 0x0F
		} else {
			out[i/2] |= (elems[i] & 0x0F) << 4
		}
	}
	return out
}

func unpackFieldVec(gf16 bool, raw []byte, n int) []byte {
	if !gf16 {
		out := make([]byte, n)
		copy(out, raw[:n])
		return out
	}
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

// upperIdx returns the packed upper-triangular index for (i, j) with 0 <= i <= j < dim.
func upperIdx(dim, i, j int) int {
	return i*dim - i*(i-1)/2 + (j - i)
}

type f2Builder struct {
	p    Parameters
	p1   []byte
	oil  []byte
	temp []byte
	f2   []byte
}

func (b *f2Builder) accumPair(i, k int) {
	v, m := b.p.v, b.p.m
	p1Slice := b.p1[upperIdx(v, i, k)*m : (upperIdx(v, i, k)+1)*m]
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
func computeF2AndP3(p Parameters, p1, p2, oil []byte) (f2, p3 []byte) {
	v, m := p.v, p.m
	temp := make([]byte, v*m*m)
	f2 = make([]byte, v*m*m)
	copy(temp, p2)
	copy(f2, p2)

	b := f2Builder{p: p, p1: p1, oil: oil, temp: temp, f2: f2}
	for i := range v {
		for k := i; k < v; k++ {
			b.accumPair(i, k)
		}
	}

	p3 = make([]byte, p.p3Elems())
	for a := range m {
		for col := a; col < m; col++ {
			p3Slice := p3[upperIdx(m, a, col)*m : (upperIdx(m, a, col)+1)*m]
			accumP3Entry(p, p3Slice, temp, p3EntryArgs{oil: oil, a: a, b: col})
		}
	}
	clearBytes(temp)
	return f2, p3
}

func mulAddSlice(p Parameters, dst, src []byte, scalar byte) {
	if scalar == 0 {
		return
	}
	for eq := range dst {
		dst[eq] ^= p.mul(src[eq], scalar)
	}
}

func evalUpperQuad(p Parameters, dim int, mat, vec []byte) []byte {
	m := p.m
	out := make([]byte, m)
	for i := range dim {
		if vec[i] == 0 {
			continue
		}
		for j := i; j < dim; j++ {
			base := upperIdx(dim, i, j) * m
			mulAddSlice(p, out, mat[base:base+m], p.mul(vec[i], vec[j]))
		}
	}
	return out
}

func evalP1Only(p Parameters, p1, vVec []byte) []byte {
	return evalUpperQuad(p, p.v, p1, vVec)
}

// solveLinearSystem solves mat * y = rhs (m x m) over GF(q) via Gaussian elimination.
func solveLinearSystem(p Parameters, mat []byte, rhs []byte) ([]byte, bool) {
	m := p.m
	aug := make([]byte, m*(m+1))
	for r := range m {
		copy(aug[r*(m+1):r*(m+1)+m], mat[r*m:(r+1)*m])
		aug[r*(m+1)+m] = rhs[r]
	}
	defer clearBytes(aug)

	for col := range m {
		if !pivotRow(p, aug, m, col) {
			return nil, false
		}
		eliminateCol(p, aug, m, col)
	}
	y := make([]byte, m)
	for r := range m {
		y[r] = aug[r*(m+1)+m]
	}
	return y, true
}

func pivotRow(p Parameters, aug []byte, m, col int) bool {
	stride := m + 1
	for r := col + 1; r < m; r++ {
		if aug[col*stride+col] == 0 && aug[r*stride+col] != 0 {
			for c := col; c < stride; c++ {
				aug[col*stride+c] ^= aug[r*stride+c]
			}
		}
	}
	piv := aug[col*stride+col]
	if piv == 0 {
		return false
	}
	invPiv := p.inv(piv)
	for c := col; c < stride; c++ {
		aug[col*stride+c] = p.mul(aug[col*stride+c], invPiv)
	}
	return true
}

func eliminateCol(p Parameters, aug []byte, m, col int) {
	stride := m + 1
	pivRow := aug[col*stride : (col+1)*stride]
	for r := range m {
		if r == col {
			continue
		}
		f := aug[r*stride+col]
		if f == 0 {
			continue
		}
		row := aug[r*stride : (r+1)*stride]
		for c := col; c < stride; c++ {
			row[c] ^= p.mul(f, pivRow[c])
		}
	}
}
