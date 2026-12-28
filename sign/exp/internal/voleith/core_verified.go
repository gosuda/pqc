package voleith

// Layer 1 Gobra-subset cleanroom VOLE-in-the-Head (VOLEitH) core:
// GF(2^128)/GF(2^192)/GF(2^256) field spec validation, GGM tree depth-sum and
// leaf/node index bounds, witness bit/byte span bounds, transposed column
// word/bit indexing, and serialized proof/opening layout bounds.
// Free of imports, locks, syscalls, clear(), range loops, and heap allocations.

const (
	voleMaxFieldWords  = 4
	voleMaxFieldBytes  = 32
	voleMaxFieldBits   = 256
	voleMaxTrees       = 32
	voleMaxTreeDepth   = 16
	voleMaxTreeLeaves  = 65536
	voleMaxWitnessBits = 65536
)

type voleConfigSpec struct {
	deg         int32
	words       int32
	witnessBits int32
	numTrees    int32
	sumDepths   int32
}

type voleProofLayout struct {
	secBytes       int32
	comBytes       int32
	witnessBytes   int32
	totalVoleBits  int32
	totalVoleBytes int32
	ivOff          int32
	dCorrOff       int32
	corrsOff       int32
	corrsLen       int32
	a1Off          int32
	chall2Off      int32
	openOff        int32
	openLen        int32
	proofSize      int32
}

type voleOpenCursor struct {
	off      int32
	depth    int32
	secBytes int32
	comBytes int32
	openLen  int32
}

type voleOpenSpan struct {
	comLo   int32
	comHi   int32
	pathLo  int32
	pathHi  int32
	nextOff int32
}

/*@
pure
decreases
@*/

func validVoleFieldSpec(deg, words int) bool {
	return (deg == 128 && words == 2) ||
		(deg == 192 && words == 3) ||
		(deg == 256 && words == 4)
}

/*@
pure
decreases
@*/

func validVoleFieldBits(fieldBits int) bool {
	return fieldBits == 128 || fieldBits == 192 || fieldBits == 256
}

/*@
pure
decreases
@*/

func validVoleSecBytes(secBytes int) bool {
	return secBytes == 16 || secBytes == 24 || secBytes == 32
}

/*@
pure
decreases
@*/

func validVoleWitnessBits(witnessBits int) bool {
	return witnessBits > 0 && witnessBits <= voleMaxWitnessBits && witnessBits%8 == 0
}

/*@
pure
decreases
@*/

func validVoleDepth(depth int) bool {
	return depth >= 1 && depth <= voleMaxTreeDepth
}

/*@
requires true
ensures  ok == validVoleFieldSpec(deg, words)
ensures  ok ==> secBytes == words*8 && comBytes == 2*secBytes && secBytes*8 == deg
ensures  ok ==> 16 <= secBytes && secBytes <= voleMaxFieldBytes && validVoleSecBytes(secBytes)
ensures  !ok ==> secBytes == 0 && comBytes == 0
@*/

func voleFieldByteSizes(deg, words int) (secBytes, comBytes int, ok bool) {
	if !validVoleFieldSpec(deg, words) {
		return 0, 0, false
	}
	secBytes = words * 8
	return secBytes, 2 * secBytes, true
}

/*@
requires forall i int :: 0 <= i && i < len(depths) ==> acc(&depths[i], 1/4)
requires forall i int :: 0 <= i && i < len(depths) ==> 0 <= depths[i] && depths[i] <= 255
ensures  forall i int :: 0 <= i && i < len(depths) ==> acc(&depths[i], 1/4)
ensures  forall i int :: 0 <= i && i < len(depths) ==> 0 <= depths[i] && depths[i] <= 255
ensures  (len(depths) < 1 || len(depths) > voleMaxTrees || !validVoleFieldBits(fieldBits)) ==> !ok
ensures  ok ==> 1 <= len(depths) && len(depths) <= voleMaxTrees && sum == fieldBits
ensures  ok ==> forall i int :: 0 <= i && i < len(depths) ==> validVoleDepth(int(depths[i]))
ensures  !ok ==> sum == 0
@*/

func voleSumDepths(depths []uint8, fieldBits int) (sum int, ok bool) {
	if len(depths) < 1 || len(depths) > voleMaxTrees || !validVoleFieldBits(fieldBits) {
		return 0, false
	}
	sum = 0
	//@ invariant 0 <= i && i <= len(depths) && 0 <= sum && sum <= i*voleMaxTreeDepth
	//@ invariant forall k int :: 0 <= k && k < len(depths) ==> acc(&depths[k], 1/4)
	//@ invariant forall k int :: 0 <= k && k < len(depths) ==> 0 <= depths[k] && depths[k] <= 255
	//@ invariant forall k int :: 0 <= k && k < i ==> validVoleDepth(int(depths[k]))
	for i := 0; i < len(depths); {
		d := int(depths[i])
		if !validVoleDepth(d) {
			return 0, false
		}
		sum += d
		i++
	}
	if sum != fieldBits {
		return 0, false
	}
	return sum, true
}

/*@
requires true
ensures  !validVoleDepth(depth) ==> !ok
ensures  ok ==> validVoleDepth(depth) && 2 <= nLeaves && nLeaves <= voleMaxTreeLeaves && totalNodes == 2*nLeaves
ensures  !ok ==> nLeaves == 0 && totalNodes == 0
@*/

func voleTreeBounds(depth int) (nLeaves, totalNodes int, ok bool) {
	if !validVoleDepth(depth) {
		return 0, 0, false
	}
	nLeaves = 1
	//@ invariant 0 <= i && i <= depth && 1 <= nLeaves && nLeaves <= voleMaxTreeLeaves
	for i := 0; i < depth; {
		if nLeaves > voleMaxTreeLeaves/2 {
			return 0, 0, false
		}
		nLeaves *= 2
		i++
	}
	if nLeaves < 2 {
		return 0, 0, false
	}
	return nLeaves, 2 * nLeaves, true
}

/*@
requires true
ensures  ok == (2 <= nLeaves && nLeaves <= voleMaxTreeLeaves && 1 <= idx && idx < nLeaves)
ensures  ok ==> left == 2*idx && right == 2*idx+1 && 2 <= left && right < 2*nLeaves
ensures  !ok ==> left == 0 && right == 0
@*/

func voleNodeChildrenBounds(idx, nLeaves int) (left, right int, ok bool) {
	if nLeaves < 2 || nLeaves > voleMaxTreeLeaves || idx < 1 || idx >= nLeaves {
		return 0, 0, false
	}
	return 2 * idx, 2*idx + 1, true
}

/*@
requires true
ensures  ok == (2 <= nLeaves && nLeaves <= voleMaxTreeLeaves && 0 <= leaf && leaf < nLeaves)
ensures  ok ==> nodeIdx == nLeaves+leaf && nLeaves <= nodeIdx && nodeIdx < 2*nLeaves
ensures  !ok ==> nodeIdx == 0
@*/

func voleLeafNodeIndex(leaf, nLeaves int) (nodeIdx int, ok bool) {
	if nLeaves < 2 || nLeaves > voleMaxTreeLeaves || leaf < 0 || leaf >= nLeaves {
		return 0, false
	}
	return nLeaves + leaf, true
}

/*@
requires true
ensures  ok == (validVoleFieldBits(fieldBits) && 0 <= colIdx && colIdx < fieldBits)
ensures  ok ==> 0 <= word && word < voleMaxFieldWords && 0 <= bitOff && bitOff < 64 && word*64+bitOff == colIdx
ensures  !ok ==> word == 0 && bitOff == 0
@*/

func voleColWordBit(colIdx, fieldBits int) (word, bitOff int, ok bool) {
	if !validVoleFieldBits(fieldBits) || colIdx < 0 || colIdx >= fieldBits {
		return 0, 0, false
	}
	return colIdx / 64, colIdx % 64, true
}

/*@
requires true
ensures  ok == (0 < totalBits && totalBits <= voleMaxWitnessBits+voleMaxFieldBits && totalBits%8 == 0 && 0 <= bitIdx && bitIdx < totalBits)
ensures  ok ==> 0 <= byteIdx && byteIdx < totalBits/8 && 0 <= bitOff && bitOff < 8 && byteIdx*8+bitOff == bitIdx
ensures  !ok ==> byteIdx == 0 && bitOff == 0
@*/

func voleBitBytePos(bitIdx, totalBits int) (byteIdx, bitOff int, ok bool) {
	if totalBits <= 0 || totalBits > voleMaxWitnessBits+voleMaxFieldBits || totalBits%8 != 0 {
		return 0, 0, false
	}
	if bitIdx < 0 || bitIdx >= totalBits {
		return 0, 0, false
	}
	return bitIdx / 8, bitIdx % 8, true
}

/*@
requires true
ensures  ok == (validVoleWitnessBits(witnessBits) && 0 <= byteIdx && byteIdx < witnessBits/8)
ensures  ok ==> lo == byteIdx*8 && hi == lo+8 && 0 <= lo && hi <= witnessBits
ensures  !ok ==> lo == 0 && hi == 0
@*/

func voleWitnessByteSpan(byteIdx, witnessBits int) (lo, hi int, ok bool) {
	if !validVoleWitnessBits(witnessBits) || byteIdx < 0 || byteIdx >= witnessBits/8 {
		return 0, 0, false
	}
	lo = byteIdx * 8
	return lo, lo + 8, true
}

/*@
requires true
ensures  ok == (validVoleSecBytes(secBytes) && 0 < witnessBytes && witnessBytes <= voleMaxWitnessBits/8 && totalVoleBytes == witnessBytes+secBytes)
ensures  ok ==> lo == witnessBytes && hi == totalVoleBytes && hi-lo == secBytes
ensures  !ok ==> lo == 0 && hi == 0
@*/

func voleExtractMaskBounds(witnessBytes, totalVoleBytes, secBytes int) (lo, hi int, ok bool) {
	if !validVoleSecBytes(secBytes) || witnessBytes <= 0 || witnessBytes > voleMaxWitnessBits/8 {
		return 0, 0, false
	}
	if totalVoleBytes != witnessBytes+secBytes {
		return 0, 0, false
	}
	return witnessBytes, totalVoleBytes, true
}

/*@
requires true
ensures  (!validVoleFieldSpec(int(spec.deg), int(spec.words)) || !validVoleWitnessBits(int(spec.witnessBits)) || spec.numTrees < 1 || spec.numTrees > voleMaxTrees || spec.sumDepths != spec.deg) ==> !ok
ensures  ok ==> validVoleFieldSpec(int(spec.deg), int(spec.words)) && validVoleWitnessBits(int(spec.witnessBits))
ensures  ok ==> lay.secBytes == spec.words*8 && lay.comBytes == 2*lay.secBytes && lay.witnessBytes == spec.witnessBits/8
ensures  ok ==> lay.totalVoleBits == spec.witnessBits+spec.deg && lay.totalVoleBytes == (spec.witnessBits+spec.deg)/8
ensures  ok ==> lay.ivOff == 0 && lay.dCorrOff == lay.secBytes && lay.corrsOff == lay.dCorrOff+lay.witnessBytes
ensures  ok ==> lay.corrsLen == (spec.numTrees-1)*lay.totalVoleBytes && lay.a1Off == lay.corrsOff+lay.corrsLen
ensures  ok ==> lay.chall2Off == lay.a1Off+lay.secBytes && lay.openOff == lay.chall2Off+lay.secBytes
ensures  ok ==> lay.openLen == spec.numTrees*lay.comBytes+spec.sumDepths*lay.secBytes
ensures  ok ==> lay.proofSize == lay.openOff+lay.openLen
ensures  ok ==> 0 < lay.dCorrOff && lay.dCorrOff < lay.corrsOff && lay.corrsOff <= lay.a1Off && lay.a1Off < lay.chall2Off && lay.chall2Off < lay.openOff && lay.openOff < lay.proofSize
@*/

func voleComputeProofLayout(spec voleConfigSpec) (lay voleProofLayout, ok bool) {
	_, _, fOK := voleFieldByteSizes(int(spec.deg), int(spec.words))
	if !fOK || !validVoleWitnessBits(int(spec.witnessBits)) || spec.numTrees < 1 || spec.numTrees > voleMaxTrees || spec.sumDepths != spec.deg {
		return voleProofLayout{}, false
	}
	secBytes := spec.words * 8
	comBytes := 2 * secBytes
	witnessBytes := spec.witnessBits / 8
	totalVoleBits := spec.witnessBits + spec.deg
	totalVoleBytes := totalVoleBits / 8
	corrsLen := (spec.numTrees - 1) * totalVoleBytes
	openLen := spec.numTrees*comBytes + spec.sumDepths*secBytes
	if corrsLen < 0 || openLen <= 0 {
		return voleProofLayout{}, false
	}
	dCorrOff := secBytes
	corrsOff := dCorrOff + witnessBytes
	a1Off := corrsOff + corrsLen
	chall2Off := a1Off + secBytes
	openOff := chall2Off + secBytes
	return voleProofLayout{
		secBytes:       secBytes,
		comBytes:       comBytes,
		witnessBytes:   witnessBytes,
		totalVoleBits:  totalVoleBits,
		totalVoleBytes: totalVoleBytes,
		ivOff:          0,
		dCorrOff:       dCorrOff,
		corrsOff:       corrsOff,
		corrsLen:       corrsLen,
		a1Off:          a1Off,
		chall2Off:      chall2Off,
		openOff:        openOff,
		openLen:        openLen,
		proofSize:      openOff + openLen,
	}, true
}

/*@
requires true
ensures  (cur.off < 0 || !validVoleDepth(int(cur.depth)) || !validVoleSecBytes(int(cur.secBytes)) || cur.comBytes != 2*cur.secBytes || cur.openLen < 0) ==> !ok
ensures  ok ==> span.comLo == cur.off && span.comHi == cur.off+cur.comBytes && span.pathLo == span.comHi && span.pathHi == span.pathLo+cur.depth*cur.secBytes && span.nextOff == span.pathHi
ensures  ok ==> 0 <= span.comLo && span.comLo < span.comHi && span.comHi < span.pathHi && span.nextOff <= cur.openLen
@*/

func voleOpenEntryBounds(cur voleOpenCursor) (span voleOpenSpan, ok bool) {
	if cur.off < 0 || !validVoleDepth(int(cur.depth)) || !validVoleSecBytes(int(cur.secBytes)) || cur.comBytes != 2*cur.secBytes || cur.openLen < 0 {
		return voleOpenSpan{}, false
	}
	pathLen := cur.depth * cur.secBytes
	need := cur.comBytes + pathLen
	if pathLen <= 0 || cur.off > cur.openLen-need {
		return voleOpenSpan{}, false
	}
	comHi := cur.off + cur.comBytes
	pathHi := comHi + pathLen
	return voleOpenSpan{
		comLo:   cur.off,
		comHi:   comHi,
		pathLo:  comHi,
		pathHi:  pathHi,
		nextOff: pathHi,
	}, true
}

/*@
requires true
ensures  (!validVoleDepth(depth) || level < 0 || level >= depth || !validVoleSecBytes(secBytes)) ==> !ok
ensures  ok ==> lo == level*secBytes && hi == lo+secBytes && 0 <= lo && hi <= depth*secBytes
ensures  !ok ==> lo == 0 && hi == 0
@*/

func volePathLevelSpan(level, depth, secBytes int) (lo, hi int, ok bool) {
	if !validVoleDepth(depth) || level < 0 || level >= depth || !validVoleSecBytes(secBytes) {
		return 0, 0, false
	}
	lo = level * secBytes
	hi = lo + secBytes
	if lo < 0 || hi > depth*secBytes {
		return 0, 0, false
	}
	return lo, hi, true
}
