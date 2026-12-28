package slhdsa

// Layer 1 Gobra-subset cleanroom FIPS 205 SLH-DSA core:
// parameter validation, 32-byte ADRS manipulation and 22-byte compression,
// WOTS+ message/checksum digit and chain-span bounds, FORS tree/auth-path
// slice bounds, hypertree layer/XMSS auth-path slice bounds, and digest/signature
// partitioning. Free of imports, locks, syscalls, clear(), range loops, and heap
// allocations.

const (
	maxN       = 32
	maxWotsLen = 67
	maxSKSize  = 4 * maxN
	maxPKSize  = 2 * maxN

	adrsSize           = 32
	adrsCompressedSize = 22

	adrsWOTSHash  uint32 = 0
	adrsWOTSPK    uint32 = 1
	adrsTree      uint32 = 2
	adrsFORSTree  uint32 = 3
	adrsFORSRoots uint32 = 4
	adrsWOTSPRF   uint32 = 5
	adrsFORSPRF   uint32 = 6
)

type paramSpec struct {
	name    string
	isSHAKE bool
	n       int
	h       int
	d       int
	hp      int
	a       int
	k       int
	m       int
	sigSize int
}

type slhDigestLayout struct {
	kaBytes   int32
	treeBits  int32
	treeBytes int32
	leafBits  int32
	leafBytes int32
}

type slhSigLayout struct {
	rOff       int32
	forsOff    int32
	forsSize   int32
	htOff      int32
	htSize     int32
	layerSize  int32
	wotsLen    int32
	treeStride int32
}

/*@
pure
decreases
@*/

func wotsLenForN(n int) int {
	return 2*n + 3
}

/*@
pure
decreases
@*/

func validSLHHashN(n int) bool {
	return n == 16 || n == 24 || n == 32
}

/*@
pure
decreases
@*/

func validSLHDims(spec paramSpec) bool {
	return validSLHHashN(spec.n) &&
		spec.h >= 63 && spec.h <= 68 &&
		spec.d >= 7 && spec.d <= 22 &&
		spec.hp >= 3 && spec.hp <= 9 &&
		spec.d*spec.hp == spec.h
}

/*@
pure
decreases
@*/

func validSLHFORS(spec paramSpec) bool {
	return spec.a >= 6 && spec.a <= 14 &&
		spec.k >= 14 && spec.k <= 35 &&
		spec.m >= 30 && spec.m <= 49 &&
		(spec.k*spec.a+7)/8+(spec.h-spec.hp+7)/8+(spec.hp+7)/8 == spec.m
}

/*@
pure
decreases
@*/

func validSLHParamSpec(spec paramSpec) bool {
	return validSLHDims(spec) &&
		validSLHFORS(spec) &&
		spec.h-spec.hp <= 64 &&
		wotsLenForN(spec.n) <= maxWotsLen &&
		spec.sigSize == spec.n+spec.k*(1+spec.a)*spec.n+spec.d*(wotsLenForN(spec.n)+spec.hp)*spec.n
}

/*@
requires true
ensures  (0 <= lo && lo <= hi && hi <= len(b)) ==> (len(res) == hi - lo && forall i int :: 0 <= i && i < hi - lo ==> &res[i] == &b[lo+i])
ensures  !(0 <= lo && lo <= hi && hi <= len(b)) ==> res == nil
@*/

func sliceRange(b []byte, lo, hi int) (res []byte) {
	if lo < 0 || hi < lo || hi > len(b) {
		return nil
	}
	return b[lo:hi]
}

/*@
requires acc(a)
ensures  acc(a)
ensures  forall i int :: 4 <= i && i < adrsSize ==> a[i] == old(a[i])
@*/

func adrsSetLayerBytes(a *[adrsSize]byte, layer uint32) {
	a[0] = byte((layer >> 24) & 0xFF)
	a[1] = byte((layer >> 16) & 0xFF)
	a[2] = byte((layer >> 8) & 0xFF)
	a[3] = byte(layer & 0xFF)
}

/*@
requires acc(a)
ensures  acc(a)
ensures  a[4] == 0 && a[5] == 0 && a[6] == 0 && a[7] == 0
ensures  forall i int :: 0 <= i && i < 4 ==> a[i] == old(a[i])
ensures  forall i int :: 16 <= i && i < adrsSize ==> a[i] == old(a[i])
@*/

func adrsSetTreeBytes(a *[adrsSize]byte, tree uint64) {
	a[4] = 0
	a[5] = 0
	a[6] = 0
	a[7] = 0
	a[8] = byte((tree >> 56) & 0xFF)
	a[9] = byte((tree >> 48) & 0xFF)
	a[10] = byte((tree >> 40) & 0xFF)
	a[11] = byte((tree >> 32) & 0xFF)
	a[12] = byte((tree >> 24) & 0xFF)
	a[13] = byte((tree >> 16) & 0xFF)
	a[14] = byte((tree >> 8) & 0xFF)
	a[15] = byte(tree & 0xFF)
}

/*@
requires acc(a)
ensures  acc(a)
ensures  forall i int :: 0 <= i && i < 16 ==> a[i] == old(a[i])
ensures  forall i int :: 20 <= i && i < adrsSize ==> a[i] == 0
@*/

func adrsSetTypeAndClearBytes(a *[adrsSize]byte, typ uint32) {
	a[16] = byte((typ >> 24) & 0xFF)
	a[17] = byte((typ >> 16) & 0xFF)
	a[18] = byte((typ >> 8) & 0xFF)
	a[19] = byte(typ & 0xFF)
	//@ invariant 20 <= i && i <= adrsSize && acc(a)
	//@ invariant forall k int :: 0 <= k && k < 16 ==> a[k] == old(a[k])
	//@ invariant forall k int :: 20 <= k && k < i ==> a[k] == 0
	for i := 20; i < adrsSize; {
		a[i] = 0
		i++
	}
}

/*@
requires acc(a)
ensures  acc(a)
ensures  forall i int :: 0 <= i && i < 20 ==> a[i] == old(a[i])
ensures  forall i int :: 24 <= i && i < adrsSize ==> a[i] == old(a[i])
@*/

func adrsSetKeyPairBytes(a *[adrsSize]byte, val uint32) {
	a[20] = byte((val >> 24) & 0xFF)
	a[21] = byte((val >> 16) & 0xFF)
	a[22] = byte((val >> 8) & 0xFF)
	a[23] = byte(val & 0xFF)
}

/*@
requires acc(a)
ensures  acc(a)
ensures  forall i int :: 0 <= i && i < 24 ==> a[i] == old(a[i])
ensures  forall i int :: 28 <= i && i < adrsSize ==> a[i] == old(a[i])
@*/

func adrsSetChainOrHeightBytes(a *[adrsSize]byte, val uint32) {
	a[24] = byte((val >> 24) & 0xFF)
	a[25] = byte((val >> 16) & 0xFF)
	a[26] = byte((val >> 8) & 0xFF)
	a[27] = byte(val & 0xFF)
}

/*@
requires acc(a)
ensures  acc(a)
ensures  forall i int :: 0 <= i && i < 28 ==> a[i] == old(a[i])
@*/

func adrsSetHashOrIndexBytes(a *[adrsSize]byte, val uint32) {
	a[28] = byte((val >> 24) & 0xFF)
	a[29] = byte((val >> 16) & 0xFF)
	a[30] = byte((val >> 8) & 0xFF)
	a[31] = byte(val & 0xFF)
}

/*@
requires acc(a, 1/4)
requires forall i int :: 20 <= i && i < 24 ==> 0 <= a[i] && a[i] <= 255
ensures  acc(a, 1/4)
ensures  forall i int :: 20 <= i && i < 24 ==> 0 <= a[i] && a[i] <= 255
ensures  kp == uint32(a[20])*16777216 + uint32(a[21])*65536 + uint32(a[22])*256 + uint32(a[23])
@*/

func adrsGetKeyPairBytes(a *[adrsSize]byte) (kp uint32) {
	return uint32(a[20])*16777216 + uint32(a[21])*65536 + uint32(a[22])*256 + uint32(a[23])
}

/*@
requires acc(a, 1/4)
ensures  acc(a, 1/4)
ensures  c[0] == a[3] && c[9] == a[19]
ensures  forall i int :: 0 <= i && i < 8 ==> c[1+i] == a[8+i]
ensures  forall i int :: 0 <= i && i < 12 ==> c[10+i] == a[20+i]
@*/

func adrsCompressBytes(a *[adrsSize]byte) (c [adrsCompressedSize]byte) {
	c[0] = a[3]
	//@ invariant 0 <= i && i <= 8 && acc(a, 1/4) && c[0] == a[3]
	//@ invariant forall k int :: 0 <= k && k < i ==> c[1+k] == a[8+k]
	for i := 0; i < 8; {
		c[1+i] = a[8+i]
		i++
	}
	c[9] = a[19]
	//@ invariant 0 <= j && j <= 12 && acc(a, 1/4) && c[0] == a[3] && c[9] == a[19]
	//@ invariant forall k int :: 0 <= k && k < 8 ==> c[1+k] == a[8+k]
	//@ invariant forall k int :: 0 <= k && k < j ==> c[10+k] == a[20+k]
	for j := 0; j < 12; {
		c[10+j] = a[20+j]
		j++
	}
	return c
}

/*@
pure
decreases
@*/

func wotsChainSpanValid(start, steps int) bool {
	return 0 <= start && 0 <= steps && start+steps <= 15
}

/*@
requires true
ensures  ok == (0 <= digit && digit <= 15)
ensures  ok ==> int(start) == digit && int(steps) == 15 - digit && int(start) + int(steps) == 15
ensures  !ok ==> start == 0 && steps == 0
@*/

func wotsVerifyChainSpan(digit int) (start, steps uint32, ok bool) {
	if digit < 0 || digit > 15 {
		return 0, 0, false
	}
	return uint32(digit), uint32(15 - digit), true
}

/*@
requires acc(out)
requires forall k int :: 0 <= k && k < len(msg) ==> acc(&msg[k], 1/4)
requires forall k int :: 0 <= k && k < len(msg) ==> 0 <= msg[k] && msg[k] <= 255
ensures  acc(out)
ensures  forall k int :: 0 <= k && k < len(msg) ==> acc(&msg[k], 1/4)
ensures  forall k int :: 0 <= k && k < len(msg) ==> 0 <= msg[k] && msg[k] <= 255
ensures  ok == ((n == 16 || n == 24 || n == 32) && len(msg) >= n)
ensures  ok ==> forall idx int :: 0 <= idx && idx < 2*n+3 ==> 0 <= out[idx] && out[idx] <= 15
@*/

func wotsMsgDigitsVerified(out *[maxWotsLen]uint32, msg []byte, n int) (ok bool) {
	if n < 16 || n > maxN || (n != 16 && n != 24 && n != 32) || len(msg) < n {
		return false
	}
	csum := 0
	//@ invariant 0 <= i && i <= n && (n == 16 || n == 24 || n == 32) && len(msg) >= n && acc(out)
	//@ invariant 0 <= csum && csum <= 30*i
	//@ invariant forall k int :: 0 <= k && k < len(msg) ==> acc(&msg[k], 1/4)
	//@ invariant forall k int :: 0 <= k && k < len(msg) ==> 0 <= msg[k] && msg[k] <= 255
	//@ invariant forall idx int :: 0 <= idx && idx < 2*i ==> 0 <= out[idx] && out[idx] <= 15
	for i := 0; i < n; {
		v := int(msg[i])
		hi := v / 16
		lo := v % 16
		out[2*i] = uint32(hi)   //nolint:gosec // hi in [0, 15]
		out[2*i+1] = uint32(lo) //nolint:gosec // lo in [0, 15]
		csum += (15 - hi) + (15 - lo)
		i++
	}
	c0 := csum / 256
	c1 := (csum / 16) % 16
	c2 := csum % 16
	out[2*n] = uint32(c0)
	out[2*n+1] = uint32(c1)
	out[2*n+2] = uint32(c2)
	return true
}

/*@
requires true
ensures  ok == validSLHParamSpec(spec)
ensures  ok ==> lay.kaBytes > 0 && lay.treeBits > 0 && lay.treeBits <= 64 && lay.treeBytes > 0 && lay.treeBytes <= 8
ensures  ok ==> lay.leafBits > 0 && lay.leafBits <= 9 && lay.leafBytes > 0 && lay.leafBytes <= 2
ensures  ok ==> int(lay.kaBytes)+int(lay.treeBytes)+int(lay.leafBytes) == spec.m
@*/

func computeSLHDigestLayout(spec paramSpec) (lay slhDigestLayout, ok bool) {
	if !validSLHParamSpec(spec) {
		return slhDigestLayout{}, false
	}
	kaBytes := (spec.k*spec.a + 7) / 8
	treeBits := spec.h - spec.hp
	treeBytes := (treeBits + 7) / 8
	leafBits := spec.hp
	leafBytes := (leafBits + 7) / 8
	return slhDigestLayout{
		kaBytes:   int32(kaBytes),   //nolint:gosec // kaBytes <= 40
		treeBits:  int32(treeBits),  //nolint:gosec // treeBits <= 64
		treeBytes: int32(treeBytes), //nolint:gosec // treeBytes <= 8
		leafBits:  int32(leafBits),  //nolint:gosec // leafBits <= 9
		leafBytes: int32(leafBytes), //nolint:gosec // leafBytes <= 2
	}, true
}

/*@
requires true
ensures  ok == validSLHParamSpec(spec)
ensures  ok ==> lay.rOff == 0 && int(lay.forsOff) == spec.n
ensures  ok ==> int(lay.forsSize) == spec.k*(1+spec.a)*spec.n && int(lay.treeStride) == (1+spec.a)*spec.n
ensures  ok ==> int(lay.wotsLen) == 2*spec.n+3 && int(lay.wotsLen) <= maxWotsLen
ensures  ok ==> int(lay.layerSize) == (2*spec.n+3+spec.hp)*spec.n
ensures  ok ==> lay.htOff == lay.forsOff+lay.forsSize && int(lay.htSize) == spec.d*int(lay.layerSize)
ensures  ok ==> int(lay.htOff)+int(lay.htSize) == spec.sigSize
@*/

func computeSLHSigLayout(spec paramSpec) (lay slhSigLayout, ok bool) {
	if !validSLHParamSpec(spec) {
		return slhSigLayout{}, false
	}
	wLen := wotsLenForN(spec.n)
	treeStride := (1 + spec.a) * spec.n
	forsSize := spec.k * treeStride
	layerSize := (wLen + spec.hp) * spec.n
	htSize := spec.d * layerSize
	return slhSigLayout{
		rOff:       0,
		forsOff:    int32(spec.n),            //nolint:gosec // n <= 32
		forsSize:   int32(forsSize),          //nolint:gosec // forsSize <= 16800
		htOff:      int32(spec.n + forsSize), //nolint:gosec // htOff <= 16832
		htSize:     int32(htSize),            //nolint:gosec // htSize <= 38624
		layerSize:  int32(layerSize),         //nolint:gosec // layerSize <= 2432
		wotsLen:    int32(wLen),              //nolint:gosec // wLen <= 67
		treeStride: int32(treeStride),        //nolint:gosec // treeStride <= 480
	}, true
}

/*@
requires true
ensures  (!validSLHParamSpec(spec) || treeIdx < 0 || treeIdx >= spec.k) ==> !ok
ensures  ok ==> validSLHParamSpec(spec) && 0 <= treeIdx && treeIdx < spec.k
ensures  ok ==> 0 <= lo && hi - lo == (1+spec.a)*spec.n && hi <= spec.k*(1+spec.a)*spec.n
ensures  !ok ==> lo == 0 && hi == 0
@*/

func forsTreeSliceBounds(spec paramSpec, treeIdx int) (lo, hi int, ok bool) {
	if !validSLHParamSpec(spec) || treeIdx < 0 || treeIdx >= spec.k {
		return 0, 0, false
	}
	stride := (1 + spec.a) * spec.n
	total := spec.k * stride
	lo = treeIdx * stride
	hi = lo + stride
	if lo < 0 || hi > total {
		return 0, 0, false
	}
	return lo, hi, true
}

/*@
requires true
ensures  (!validSLHParamSpec(spec) || treeBase < 0 || height < 0 || height >= spec.a) ==> !ok
ensures  ok ==> validSLHParamSpec(spec) && 0 <= treeBase && 0 <= height && height < spec.a
ensures  ok ==> lo == treeBase+(1+height)*spec.n && hi - lo == spec.n && hi <= treeBase+(1+spec.a)*spec.n
ensures  !ok ==> lo == 0 && hi == 0
@*/

func forsAuthPathBounds(spec paramSpec, treeBase, height int) (lo, hi int, ok bool) {
	if !validSLHParamSpec(spec) || treeBase < 0 || height < 0 || height >= spec.a {
		return 0, 0, false
	}
	lo = treeBase + (1+height)*spec.n
	hi = lo + spec.n
	if hi > treeBase+(1+spec.a)*spec.n {
		return 0, 0, false
	}
	return lo, hi, true
}

/*@
requires true
ensures  (!validSLHParamSpec(spec) || layer < 0 || layer >= spec.d) ==> !ok
ensures  ok ==> validSLHParamSpec(spec) && 0 <= layer && layer < spec.d
ensures  ok ==> 0 <= lo && hi - lo == (2*spec.n+3+spec.hp)*spec.n && hi <= spec.d*(2*spec.n+3+spec.hp)*spec.n
ensures  !ok ==> lo == 0 && hi == 0
@*/

func htLayerSliceBounds(spec paramSpec, layer int) (lo, hi int, ok bool) {
	if !validSLHParamSpec(spec) || layer < 0 || layer >= spec.d {
		return 0, 0, false
	}
	layerSize := (wotsLenForN(spec.n) + spec.hp) * spec.n
	total := spec.d * layerSize
	lo = layer * layerSize
	hi = lo + layerSize
	if lo < 0 || hi > total {
		return 0, 0, false
	}
	return lo, hi, true
}

/*@
requires true
ensures  (!validSLHParamSpec(spec) || height < 0 || height >= spec.hp) ==> !ok
ensures  ok ==> validSLHParamSpec(spec) && 0 <= height && height < spec.hp
ensures  ok ==> (2*spec.n+3)*spec.n <= lo && hi - lo == spec.n && hi <= (2*spec.n+3+spec.hp)*spec.n
ensures  !ok ==> lo == 0 && hi == 0
@*/

func xmssAuthSliceBounds(spec paramSpec, height int) (lo, hi int, ok bool) {
	if !validSLHParamSpec(spec) || height < 0 || height >= spec.hp {
		return 0, 0, false
	}
	authOff := wotsLenForN(spec.n) * spec.n
	lo = authOff + height*spec.n
	hi = lo + spec.n
	if lo < authOff || hi > (wotsLenForN(spec.n)+spec.hp)*spec.n {
		return 0, 0, false
	}
	return lo, hi, true
}
