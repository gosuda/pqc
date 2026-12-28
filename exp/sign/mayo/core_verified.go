package mayo

// Layer 1 Gobra-subset cleanroom MAYO parameter, nibble codec, matrix layout,
// and verification bounds core (MAYO-1/2/3/5 over GF(16)). Free of imports,
// locks, syscalls, clear(), range loops, heap allocations, floats, and hardware division.

const (
	mayoID1 uint8 = 1
	mayoID2 uint8 = 2
	mayoID3 uint8 = 3
	mayoID5 uint8 = 4

	mayoSeedPKSizeCore = 16
	mayoSeedSKSizeCore = 32
	mayoSaltSizeCore   = 24
	mayoMaxContextLen  = 255

	mayoMaxDim  = 256
	mayoMaxM    = 142
	mayoMaxCols = 144
)

type mayoParamSpec struct {
	id uint8
	n  int32
	m  int32
	o  int32
	k  int32
}

type mayoSizeLayout struct {
	v        int32
	cols     int32
	p1Elems  int32
	p2Elems  int32
	p3Elems  int32
	pkSize   int32
	skSize   int32
	sigSplit int32
	sigSize  int32
}

/*@
pure
decreases
@*/

func validMAYO1Spec(spec mayoParamSpec) bool {
	return spec.id == mayoID1 && spec.n == 88 && spec.m == 80 && spec.o == 8 && spec.k == 10
}

/*@
pure
decreases
@*/

func validMAYO2Spec(spec mayoParamSpec) bool {
	return spec.id == mayoID2 && spec.n == 86 && spec.m == 64 && spec.o == 13 && spec.k == 5
}

/*@
pure
decreases
@*/

func validMAYO3Spec(spec mayoParamSpec) bool {
	return spec.id == mayoID3 && spec.n == 118 && spec.m == 108 && spec.o == 10 && spec.k == 11
}

/*@
pure
decreases
@*/

func validMAYO5Spec(spec mayoParamSpec) bool {
	return spec.id == mayoID5 && spec.n == 154 && spec.m == 142 && spec.o == 12 && spec.k == 12
}

/*@
pure
decreases
@*/

func validMAYOSpec(spec mayoParamSpec) bool {
	return validMAYO1Spec(spec) || validMAYO2Spec(spec) || validMAYO3Spec(spec) || validMAYO5Spec(spec)
}

/*@
pure
decreases
@*/

func mayoNibbleByteLen(elems int) int {
	return (elems + 1) / 2
}

/*@
pure
decreases
@*/

func mayoUpperCount(dim int) int {
	return dim * (dim + 1) / 2
}

/*@
requires true
ensures  ok == validMAYOSpec(spec)
ensures  ok ==> lay.v == spec.n - spec.o && lay.v > 0
ensures  ok ==> lay.cols == spec.k*spec.o && lay.cols >= spec.m && lay.cols <= mayoMaxCols
ensures  ok ==> int(lay.p1Elems) == mayoUpperCount(int(lay.v))*int(spec.m)
ensures  ok ==> lay.p2Elems == lay.v*spec.o*spec.m
ensures  ok ==> int(lay.p3Elems) == mayoUpperCount(int(spec.o))*int(spec.m)
ensures  ok ==> int(lay.pkSize) == mayoSeedPKSizeCore + mayoNibbleByteLen(int(lay.p3Elems))
ensures  ok ==> lay.skSize == mayoSeedSKSizeCore
ensures  ok ==> int(lay.sigSplit) == mayoNibbleByteLen(int(spec.k*spec.n))
ensures  ok ==> lay.sigSize == lay.sigSplit + mayoSaltSizeCore
ensures  !ok ==> lay.pkSize == 0 && lay.sigSize == 0
@*/

func computeMAYOSizes(spec mayoParamSpec) (lay mayoSizeLayout, ok bool) {
	if !validMAYOSpec(spec) {
		return mayoSizeLayout{}, false
	}
	v := spec.n - spec.o
	cols := spec.k * spec.o
	p1Elems := (v * (v + 1) / 2) * spec.m
	p2Elems := v * spec.o * spec.m
	p3Elems := (spec.o * (spec.o + 1) / 2) * spec.m
	sigSplit := (spec.k*spec.n + 1) / 2
	return mayoSizeLayout{
		v:        v,
		cols:     cols,
		p1Elems:  p1Elems,
		p2Elems:  p2Elems,
		p3Elems:  p3Elems,
		pkSize:   mayoSeedPKSizeCore + (p3Elems+1)/2,
		skSize:   mayoSeedSKSizeCore,
		sigSplit: sigSplit,
		sigSize:  sigSplit + mayoSaltSizeCore,
	}, true
}

/*@
requires true
ensures  (dim < 1 || dim > mayoMaxDim || i < 0 || i > j || j >= dim) ==> !ok
ensures  ok ==> 1 <= dim && dim <= mayoMaxDim && 0 <= i && i <= j && j < dim
ensures  ok ==> 0 <= idx && idx < mayoUpperCount(dim)
ensures  !ok ==> idx == 0
@*/

func mayoUpperIdxVerified(dim, i, j int) (idx int, ok bool) {
	if dim < 1 || dim > mayoMaxDim || i < 0 || i > j || j >= dim {
		return 0, false
	}
	total := mayoUpperCount(dim)
	idx = i*dim - i*(i-1)/2 + (j - i)
	if idx < 0 || idx >= total {
		return 0, false
	}
	return idx, true
}

/*@
requires forall k int :: 0 <= k && k < len(elems) ==> acc(&elems[k], 1/4)
requires forall k int :: 0 <= k && k < len(elems) ==> 0 <= elems[k] && elems[k] <= 255
requires forall k int :: 0 <= k && k < len(out) ==> acc(&out[k])
ensures  forall k int :: 0 <= k && k < len(elems) ==> acc(&elems[k], 1/4)
ensures  forall k int :: 0 <= k && k < len(elems) ==> 0 <= elems[k] && elems[k] <= 255
ensures  forall k int :: 0 <= k && k < len(out) ==> acc(&out[k])
ensures  ok == (len(out) == mayoNibbleByteLen(len(elems)))
@*/

func mayoPackNibblesVerified(elems, out []byte) (ok bool) {
	n := len(elems)
	if len(out) != mayoNibbleByteLen(n) {
		return false
	}
	//@ invariant 0 <= i && i <= n && n == len(elems) && len(out) == (n+1)/2
	//@ invariant forall k int :: 0 <= k && k < n ==> acc(&elems[k], 1/4)
	//@ invariant forall k int :: 0 <= k && k < n ==> 0 <= elems[k] && elems[k] <= 255
	//@ invariant forall k int :: 0 <= k && k < len(out) ==> acc(&out[k])
	//@ invariant i%2 == 1 ==> 0 <= out[i/2] && out[i/2] < 16
	for i := 0; i < n; {
		nib := int(elems[i]) % 16
		if i%2 == 0 {
			out[i/2] = byte(nib) //nolint:gosec // nib in [0, 15]
		} else {
			out[i/2] = byte(int(out[i/2]) + nib*16) //nolint:gosec // sum <= 255
		}
		i++
	}
	return true
}

/*@
requires forall k int :: 0 <= k && k < len(raw) ==> acc(&raw[k], 1/4)
requires forall k int :: 0 <= k && k < len(raw) ==> 0 <= raw[k] && raw[k] <= 255
requires forall k int :: 0 <= k && k < len(out) ==> acc(&out[k])
ensures  forall k int :: 0 <= k && k < len(raw) ==> acc(&raw[k], 1/4)
ensures  forall k int :: 0 <= k && k < len(raw) ==> 0 <= raw[k] && raw[k] <= 255
ensures  forall k int :: 0 <= k && k < len(out) ==> acc(&out[k])
ensures  ok == (n >= 0 && len(out) == n && len(raw) >= mayoNibbleByteLen(n))
ensures  ok ==> forall k int :: 0 <= k && k < n ==> 0 <= out[k] && out[k] < 16
@*/

func mayoUnpackNibblesVerified(raw []byte, n int, out []byte) (ok bool) {
	if n < 0 || len(out) != n || len(raw) < mayoNibbleByteLen(n) {
		return false
	}
	//@ invariant 0 <= i && i <= n && len(out) == n && len(raw) >= (n+1)/2
	//@ invariant forall k int :: 0 <= k && k < len(raw) ==> acc(&raw[k], 1/4)
	//@ invariant forall k int :: 0 <= k && k < len(raw) ==> 0 <= raw[k] && raw[k] <= 255
	//@ invariant forall k int :: 0 <= k && k < n ==> acc(&out[k])
	//@ invariant forall k int :: 0 <= k && k < i ==> 0 <= out[k] && out[k] < 16
	for i := 0; i < n; {
		b := int(raw[i/2])
		if i%2 == 0 {
			out[i] = byte(b % 16) //nolint:gosec // in [0, 15]
		} else {
			out[i] = byte(b / 16) //nolint:gosec // in [0, 15]
		}
		i++
	}
	return true
}

/*@
requires true
ensures  ok == (1 <= m && m <= mayoMaxM && m <= cols && cols <= mayoMaxCols)
ensures  ok ==> stride == cols + 1 && augLen == m*stride && augLen > 0
ensures  !ok ==> stride == 0 && augLen == 0
@*/

func mayoLinSysLayout(m, cols int) (stride, augLen int, ok bool) {
	if m < 1 || m > mayoMaxM || cols < m || cols > mayoMaxCols {
		return 0, 0, false
	}
	stride = cols + 1
	return stride, m * stride, true
}

/*@
requires true
ensures  (rows < 1 || rows > mayoMaxDim || cols < 1 || cols > mayoMaxDim || r < 0 || r >= rows) ==> !ok
ensures  ok ==> 1 <= rows && rows <= mayoMaxDim && 1 <= cols && cols <= mayoMaxDim && 0 <= r && r < rows
ensures  ok ==> lo == r*cols && hi == lo + cols && 0 <= lo && hi <= rows*cols
ensures  !ok ==> lo == 0 && hi == 0
@*/

func mayoMatrixRowBounds(rows, cols, r int) (lo, hi int, ok bool) {
	if rows < 1 || rows > mayoMaxDim || cols < 1 || cols > mayoMaxDim || r < 0 || r >= rows {
		return 0, 0, false
	}
	lo = r * cols
	hi = lo + cols
	if lo < 0 || hi > rows*cols {
		return 0, 0, false
	}
	return lo, hi, true
}

/*@
requires true
ensures  ok == (k == 5 || k == 10 || k == 11 || k == 12)
ensures  ok ==> count == mayoUpperCount(k) && 0 < count && count <= 78
ensures  !ok ==> count == 0
@*/

func mayoWhippedTermCount(k int) (count int, ok bool) {
	if k != 5 && k != 10 && k != 11 && k != 12 {
		return 0, false
	}
	return mayoUpperCount(k), true
}

/*@
requires true
ensures  ok ==> validMAYOSpec(spec) && 0 <= ctxLen && ctxLen <= mayoMaxContextLen
ensures  ok ==> pkLen == mayoSeedPKSizeCore + mayoNibbleByteLen(mayoUpperCount(int(spec.o))*int(spec.m))
ensures  ok ==> sigSplit == mayoNibbleByteLen(int(spec.k*spec.n)) && sigLen == sigSplit + mayoSaltSizeCore
ensures  !ok ==> sigSplit == 0
@*/

func mayoVerifyInputsValid(spec mayoParamSpec, pkLen, sigLen, ctxLen int) (sigSplit int, ok bool) {
	lay, valid := computeMAYOSizes(spec)
	if !valid || ctxLen < 0 || ctxLen > mayoMaxContextLen {
		return 0, false
	}
	if pkLen != int(lay.pkSize) || sigLen != int(lay.sigSize) {
		return 0, false
	}
	return int(lay.sigSplit), true
}
