package uov

// Layer 1 Gobra-subset cleanroom UOV parameter, GF(16)/GF(256) codec, quadratic
// map slice bounds, linear system layout, and verification bounds core (OV-Ip/Is/III/V).
// Free of imports, locks, syscalls, clear(), range loops, heap allocations, floats,
// and hardware division.

const (
	uovIDIp  uint8 = 1
	uovIDIs  uint8 = 2
	uovIDIII uint8 = 3
	uovIDV   uint8 = 4

	uovSeedPKSizeCore = 16
	uovSeedSKSizeCore = 32
	uovSaltSizeCore   = 16
	uovMaxContextLen  = 255

	uovMaxDim = 256
	uovMaxV   = 148
	uovMaxM   = 96
)

type uovParamSpec struct {
	id   uint8
	gf16 bool
	n    int32
	m    int32
	v    int32
}

type uovSizeLayout struct {
	p1Elems  int32
	p2Elems  int32
	p3Elems  int32
	p1Bytes  int32
	p2Bytes  int32
	pkSize   int32
	skSize   int32
	sigSplit int32
	sigSize  int32
}

/*@
pure
decreases
@*/

func validOVIpSpec(spec uovParamSpec) bool {
	return spec.id == uovIDIp && !spec.gf16 && spec.n == 112 && spec.m == 44 && spec.v == 68
}

/*@
pure
decreases
@*/

func validOVIsSpec(spec uovParamSpec) bool {
	return spec.id == uovIDIs && spec.gf16 && spec.n == 160 && spec.m == 64 && spec.v == 96
}

/*@
pure
decreases
@*/

func validOVIIISpec(spec uovParamSpec) bool {
	return spec.id == uovIDIII && !spec.gf16 && spec.n == 184 && spec.m == 72 && spec.v == 112
}

/*@
pure
decreases
@*/

func validOVVSpec(spec uovParamSpec) bool {
	return spec.id == uovIDV && !spec.gf16 && spec.n == 244 && spec.m == 96 && spec.v == 148
}

/*@
pure
decreases
@*/

func validUOVSpec(spec uovParamSpec) bool {
	return validOVIpSpec(spec) || validOVIsSpec(spec) || validOVIIISpec(spec) || validOVVSpec(spec)
}

/*@
pure
decreases
@*/

func uovUpperCount(dim int) int {
	return dim * (dim + 1) / 2
}

/*@
pure
decreases
@*/

func validUOVQuadArgs(dim, m, i, j int) bool {
	return 1 <= dim && dim <= uovMaxV && 1 <= m && m <= uovMaxM && 0 <= i && i <= j && j < dim
}

/*@
requires true
ensures  ok == (elems >= 0)
ensures  ok && gf16 ==> res == (elems + 1) / 2
ensures  ok && !gf16 ==> res == elems
ensures  ok ==> 0 <= res && res <= elems
ensures  !ok ==> res == 0
@*/

func uovPackBytesCore(gf16 bool, elems int) (res int, ok bool) {
	if elems < 0 {
		return 0, false
	}
	if gf16 {
		return (elems + 1) / 2, true
	}
	return elems, true
}

/*@
requires elems >= 0
ensures  gf16 ==> res == (elems + 1) / 2
ensures  !gf16 ==> res == elems
ensures  0 <= res && res <= elems
@*/

func uovPackBytesI32(gf16 bool, elems int32) (res int32) {
	if gf16 {
		return (elems + 1) / 2
	}
	return elems
}

/*@
requires true
ensures  ok == validUOVSpec(spec)
ensures  ok ==> int(lay.p1Elems) == uovUpperCount(int(spec.v))*int(spec.m)
ensures  ok ==> lay.p2Elems == spec.v*spec.m*spec.m
ensures  ok ==> int(lay.p3Elems) == uovUpperCount(int(spec.m))*int(spec.m)
ensures  ok ==> lay.skSize == uovSeedSKSizeCore
ensures  ok ==> lay.sigSize == lay.sigSplit + uovSaltSizeCore
ensures  ok && spec.gf16 ==> lay.p1Bytes == (lay.p1Elems+1)/2 && lay.p2Bytes == (lay.p2Elems+1)/2 && lay.pkSize == uovSeedPKSizeCore + (lay.p3Elems+1)/2 && lay.sigSplit == (spec.n+1)/2
ensures  ok && !spec.gf16 ==> lay.p1Bytes == lay.p1Elems && lay.p2Bytes == lay.p2Elems && lay.pkSize == uovSeedPKSizeCore + lay.p3Elems && lay.sigSplit == spec.n
ensures  !ok ==> lay.pkSize == 0 && lay.sigSize == 0
@*/

func computeUOVSizes(spec uovParamSpec) (lay uovSizeLayout, ok bool) {
	if !validUOVSpec(spec) {
		return uovSizeLayout{}, false
	}
	p1Elems := (spec.v * (spec.v + 1) / 2) * spec.m
	p2Elems := spec.v * spec.m * spec.m
	p3Elems := (spec.m * (spec.m + 1) / 2) * spec.m
	p1Bytes := uovPackBytesI32(spec.gf16, p1Elems)
	p2Bytes := uovPackBytesI32(spec.gf16, p2Elems)
	p3Bytes := uovPackBytesI32(spec.gf16, p3Elems)
	sigSplit := uovPackBytesI32(spec.gf16, spec.n)
	return uovSizeLayout{
		p1Elems:  p1Elems,
		p2Elems:  p2Elems,
		p3Elems:  p3Elems,
		p1Bytes:  p1Bytes,
		p2Bytes:  p2Bytes,
		pkSize:   uovSeedPKSizeCore + p3Bytes,
		skSize:   uovSeedSKSizeCore,
		sigSplit: sigSplit,
		sigSize:  sigSplit + uovSaltSizeCore,
	}, true
}

/*@
requires true
ensures  (dim < 1 || dim > uovMaxDim || i < 0 || i > j || j >= dim) ==> !ok
ensures  ok ==> 1 <= dim && dim <= uovMaxDim && 0 <= i && i <= j && j < dim
ensures  ok ==> 0 <= idx && idx < uovUpperCount(dim)
ensures  !ok ==> idx == 0
@*/

func uovUpperIdxVerified(dim, i, j int) (idx int, ok bool) {
	if dim < 1 || dim > uovMaxDim || i < 0 || i > j || j >= dim {
		return 0, false
	}
	total := uovUpperCount(dim)
	idx = i*dim - i*(i-1)/2 + (j - i)
	if idx < 0 || idx >= total {
		return 0, false
	}
	return idx, true
}

/*@
requires true
ensures  !validUOVQuadArgs(dim, m, i, j) ==> !ok
ensures  ok ==> 0 <= lo && hi == lo + m && hi <= uovUpperCount(dim)*m
ensures  !ok ==> lo == 0 && hi == 0
@*/

func uovQuadMapSliceBounds(dim, m, i, j int) (lo, hi int, ok bool) {
	if !validUOVQuadArgs(dim, m, i, j) {
		return 0, 0, false
	}
	idx, idxOK := uovUpperIdxVerified(dim, i, j)
	if !idxOK {
		return 0, 0, false
	}
	total := uovUpperCount(dim) * m
	lo = idx * m
	hi = lo + m
	if lo < 0 || hi > total {
		return 0, 0, false
	}
	return lo, hi, true
}

/*@
requires forall k int :: 0 <= k && k < len(elems) ==> acc(&elems[k], 1/4)
requires forall k int :: 0 <= k && k < len(elems) ==> 0 <= elems[k] && elems[k] <= 255
requires forall k int :: 0 <= k && k < len(out) ==> acc(&out[k])
ensures  forall k int :: 0 <= k && k < len(elems) ==> acc(&elems[k], 1/4)
ensures  forall k int :: 0 <= k && k < len(elems) ==> 0 <= elems[k] && elems[k] <= 255
ensures  forall k int :: 0 <= k && k < len(out) ==> acc(&out[k])
ensures  ok ==> (gf16 ==> len(out) == (len(elems)+1)/2) && (!gf16 ==> len(out) == len(elems))
@*/

func uovPackFieldVecVerified(gf16 bool, elems, out []byte) (ok bool) {
	n := len(elems)
	need, needOK := uovPackBytesCore(gf16, n)
	if !needOK || len(out) != need {
		return false
	}
	if !gf16 {
		//@ invariant 0 <= i && i <= n && n == len(elems) && len(out) == n
		//@ invariant forall k int :: 0 <= k && k < n ==> acc(&elems[k], 1/4)
		//@ invariant forall k int :: 0 <= k && k < n ==> 0 <= elems[k] && elems[k] <= 255
		//@ invariant forall k int :: 0 <= k && k < n ==> acc(&out[k])
		for i := 0; i < n; {
			out[i] = elems[i]
			i++
		}
		return true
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
ensures  ok ==> n >= 0 && len(out) == n
ensures  ok && gf16 ==> len(raw) >= (n+1)/2 && (forall k int :: 0 <= k && k < n ==> 0 <= out[k] && out[k] < 16)
ensures  ok && !gf16 ==> len(raw) >= n
@*/

func uovUnpackFieldVecVerified(gf16 bool, raw []byte, n int, out []byte) (ok bool) {
	need, needOK := uovPackBytesCore(gf16, n)
	if !needOK || len(out) != n || len(raw) < need {
		return false
	}
	if !gf16 {
		//@ invariant 0 <= i && i <= n && len(out) == n && len(raw) >= n
		//@ invariant forall k int :: 0 <= k && k < len(raw) ==> acc(&raw[k], 1/4)
		//@ invariant forall k int :: 0 <= k && k < len(raw) ==> 0 <= raw[k] && raw[k] <= 255
		//@ invariant forall k int :: 0 <= k && k < n ==> acc(&out[k])
		for i := 0; i < n; {
			out[i] = raw[i]
			i++
		}
		return true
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
ensures  ok == (m == 44 || m == 64 || m == 72 || m == 96)
ensures  ok ==> stride == m + 1 && augLen == m*stride && augLen > 0
ensures  !ok ==> stride == 0 && augLen == 0
@*/

func uovLinSysLayout(m int) (stride, augLen int, ok bool) {
	if m != 44 && m != 64 && m != 72 && m != 96 {
		return 0, 0, false
	}
	stride = m + 1
	return stride, m * stride, true
}

/*@
requires true
ensures  ok ==> validUOVSpec(spec) && 0 <= ctxLen && ctxLen <= uovMaxContextLen
ensures  ok ==> sigLen == sigSplit + uovSaltSizeCore
ensures  ok && spec.gf16 ==> sigSplit == int((spec.n+1)/2) && pkLen == uovSeedPKSizeCore + (uovUpperCount(int(spec.m))*int(spec.m)+1)/2
ensures  ok && !spec.gf16 ==> sigSplit == int(spec.n) && pkLen == uovSeedPKSizeCore + uovUpperCount(int(spec.m))*int(spec.m)
ensures  !ok ==> sigSplit == 0
@*/

func uovVerifyInputsValid(spec uovParamSpec, pkLen, sigLen, ctxLen int) (sigSplit int, ok bool) {
	lay, valid := computeUOVSizes(spec)
	if !valid || ctxLen < 0 || ctxLen > uovMaxContextLen {
		return 0, false
	}
	if pkLen != int(lay.pkSize) || sigLen != int(lay.sigSize) {
		return 0, false
	}
	return int(lay.sigSplit), true
}
