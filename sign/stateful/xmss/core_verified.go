package xmss

// Layer 1 Gobra-verified RFC 8391 / SP 800-208 XMSS and XMSS^MT core:
// parameter dimension validation, PK/signature size computation, WOTS+ base-16
// digit/checksum and chain-span bounds, L-tree and Merkle subtree node bounds,
// auth-path sibling/parent steps, and multi-tree layer/index/prefix framing bounds.
// Free of imports, locks, syscalls, clear(), range loops, and heap allocations.

const (
	xmssN              = 32
	xmssW              = 16
	xmssOTSLen         = 67
	xmssPKSize         = 68
	xmssMaxTreeH       = 20
	xmssMaxFullH       = 60
	xmssMaxLayers      = 12
	xmssMaxIdxBytes    = 8
	xmssMaxLeaves      = 1048576
	xmssMaxShiftMul256 = 72057594037927935
)

type xmssParamDims struct {
	oid      uint32
	isMT     bool
	n        int32
	w        int32
	otsLen   int32
	fullH    int32
	layers   int32
	treeH    int32
	idxBytes int32
}

/*@
pure
decreases
@*/

func validXMSSBaseDimsCore(d xmssParamDims) bool {
	return d.oid != 0 && d.n == xmssN && d.w == xmssW && d.otsLen == xmssOTSLen
}

/*@
pure
decreases
@*/

func validXMSSTreeDimsCore(d xmssParamDims) bool {
	return 1 <= d.treeH && d.treeH <= xmssMaxTreeH &&
		1 <= d.layers && d.layers <= xmssMaxLayers &&
		int(d.fullH) == int(d.treeH)*int(d.layers) && d.fullH <= xmssMaxFullH
}

/*@
pure
decreases
@*/

func validXMSSDimsCore(d xmssParamDims) bool {
	return validXMSSBaseDimsCore(d) &&
		validXMSSTreeDimsCore(d) &&
		1 <= d.idxBytes && d.idxBytes <= xmssMaxIdxBytes &&
		((!d.isMT && d.layers == 1) || (d.isMT && d.layers >= 2))
}

/*@
requires true
ensures  ok == validXMSSDimsCore(d)
ensures  ok ==> (pkSize == xmssPKSize && otsBytes == int(d.otsLen)*int(d.n) && authBytes == int(d.treeH)*int(d.n) && layerBytes == otsBytes+authBytes)
ensures  ok ==> (sigSize == int(d.idxBytes)+int(d.n)+int(d.layers)*layerBytes && sigSize > int(d.idxBytes)+int(d.n))
ensures  !ok ==> (pkSize == 0 && otsBytes == 0 && authBytes == 0 && layerBytes == 0 && sigSize == 0)
@*/

func xmssSizesCore(d xmssParamDims) (pkSize, otsBytes, authBytes, layerBytes, sigSize int, ok bool) {
	if !validXMSSDimsCore(d) {
		return 0, 0, 0, 0, 0, false
	}
	n := int(d.n)
	pkSize = 4 + 2*n
	otsBytes = int(d.otsLen) * n
	authBytes = int(d.treeH) * n
	layerBytes = otsBytes + authBytes
	sigSize = int(d.idxBytes) + n + int(d.layers)*layerBytes
	return pkSize, otsBytes, authBytes, layerBytes, sigSize, true
}

/*@
requires acc(msg, 1/8) && acc(lengths)
ensures  acc(msg, 1/8) && acc(lengths)
ensures  forall idx int :: 0 <= idx && idx < xmssOTSLen ==> 0 <= lengths[idx] && lengths[idx] <= 15
@*/

func xmssBaseW16Core(msg *[xmssN]byte, lengths *[xmssOTSLen]uint8) {
	csum := 0
	//@ invariant 0 <= i && i <= xmssN && 0 <= csum && csum <= 30*i
	//@ invariant acc(msg, 1/8) && acc(lengths)
	//@ invariant forall idx int :: 0 <= idx && idx < 2*i ==> 0 <= lengths[idx] && lengths[idx] <= 15
	for i := 0; i < xmssN; {
		v := int(msg[i])
		if v < 0 || v > 255 {
			v = 0
		}
		hi := v / 16
		lo := v % 16
		lengths[2*i] = uint8(hi)
		lengths[2*i+1] = uint8(lo)
		csum += (15 - hi) + (15 - lo)
		i++
	}
	c0 := csum / 256
	c1 := (csum / 16) % 16
	c2 := csum % 16
	lengths[64] = uint8(c0)
	lengths[65] = uint8(c1)
	lengths[66] = uint8(c2)
}

/*@
requires true
ensures  ok == (0 <= start && 0 <= steps && start+steps <= 15)
ensures  ok ==> (endStep == start+steps && 0 <= endStep && endStep <= 15)
ensures  !ok ==> endStep == 0
@*/

func xmssWOTSChainSpanCore(start, steps int) (endStep int, ok bool) {
	if start < 0 || steps < 0 || start+steps > 15 {
		return 0, false
	}
	return start + steps, true
}

/*@
requires true
ensures  ok == (digit <= 15)
ensures  ok ==> (start == digit && steps == 15-digit && int(start)+int(steps) == 15)
ensures  !ok ==> (start == 0 && steps == 0)
@*/

func xmssWOTSVerifySpanCore(digit uint8) (start, steps uint8, ok bool) {
	if digit > 15 {
		return uint8(0), uint8(0), false
	}
	return digit, 15 - digit, true
}

/*@
requires true
ensures  ok == (2 <= lLen && lLen <= xmssOTSLen)
ensures  ok ==> (pairs == lLen/2 && pairs >= 1 && 2*pairs <= lLen && 1 <= nextLen && nextLen < lLen)
ensures  ok ==> (hasOdd == (lLen%2 == 1) && (hasOdd ==> (2*pairs == lLen-1 && nextLen == pairs+1)) && (!hasOdd ==> nextLen == pairs))
ensures  !ok ==> (pairs == 0 && !hasOdd && nextLen == 0)
@*/

func xmssLTreeStepCore(lLen int) (pairs int, hasOdd bool, nextLen int, ok bool) {
	if lLen < 2 || lLen > xmssOTSLen {
		return 0, false, 0, false
	}
	pairs = lLen / 2
	if lLen%2 == 1 {
		return pairs, true, pairs + 1, true
	}
	return pairs, false, pairs, true
}

/*@
requires true
ensures  ok ==> (1 <= treeH && treeH <= xmssMaxTreeH && 2 <= leaves && leaves <= xmssMaxLeaves && totalNodes == 2*leaves && totalNodes%2 == 0)
ensures  !ok ==> (leaves == 0 && totalNodes == 0)
@*/

func xmssSubtreeNodeCountCore(treeH int) (leaves, totalNodes int, ok bool) {
	if treeH < 1 || treeH > xmssMaxTreeH {
		return 0, 0, false
	}
	leaves = 1
	//@ invariant 0 <= i && i <= treeH && 1 <= leaves && leaves <= xmssMaxLeaves
	//@ invariant i >= 1 ==> leaves >= 2
	for i := 0; i < treeH; {
		if leaves > xmssMaxLeaves/2 {
			return 0, 0, false
		}
		leaves = leaves * 2
		i++
	}
	return leaves, 2 * leaves, true
}

/*@
requires true
ensures  ok == (levelSize >= 1 && 0 <= idx && idx < levelSize && totalNodes >= 4*levelSize)
ensures  ok ==> (parent == levelSize+idx && left == 2*parent && right == 2*parent+1)
ensures  ok ==> (1 <= parent && parent < totalNodes && 0 <= left && left < totalNodes && 0 <= right && right < totalNodes)
ensures  !ok ==> (parent == 0 && left == 0 && right == 0)
@*/

func xmssSubtreeParentCore(levelSize, idx, totalNodes int) (parent, left, right int, ok bool) {
	if levelSize < 1 || idx < 0 || idx >= levelSize || totalNodes < 4*levelSize {
		return 0, 0, 0, false
	}
	parent = levelSize + idx
	left = 2 * parent
	right = left + 1
	return parent, left, right, true
}

/*@
requires true
ensures  ok == (totalNodes >= 4 && totalNodes%2 == 0 && 2 <= nodeIdx && nodeIdx < totalNodes)
ensures  ok ==> (1 <= parent && parent == nodeIdx/2 && parent < nodeIdx && 2 <= sibling && sibling < totalNodes)
ensures  ok ==> (isRight ==> sibling == nodeIdx-1)
ensures  ok ==> (!isRight ==> sibling == nodeIdx+1)
ensures  !ok ==> (sibling == 0 && parent == 0 && !isRight)
@*/

func xmssAuthSiblingCore(nodeIdx, totalNodes int) (sibling, parent int, isRight bool, ok bool) {
	if totalNodes < 4 || totalNodes%2 != 0 || nodeIdx < 2 || nodeIdx >= totalNodes {
		return 0, 0, false, false
	}
	parent = nodeIdx / 2
	if nodeIdx%2 == 1 {
		return nodeIdx - 1, parent, true, true
	}
	return nodeIdx + 1, parent, false, true
}

/*@
requires 0 <= curTreeIdx
ensures  (treeH < 1 || treeH > xmssMaxTreeH) ==> !ok
ensures  ok ==> (1 <= treeH && treeH <= xmssMaxTreeH && leafIdx < xmssMaxLeaves && nextTreeIdx <= curTreeIdx)
ensures  !ok ==> (leafIdx == 0 && nextTreeIdx == 0)
@*/

func xmssStepTreeCoordCore(curTreeIdx uint64, treeH int) (leafIdx uint32, nextTreeIdx uint64, ok bool) {
	if treeH < 1 || treeH > xmssMaxTreeH {
		return uint32(0), uint64(0), false
	}
	nextTreeIdx = curTreeIdx
	bit := uint32(1)
	//@ invariant 0 <= i && i <= treeH && 1 <= bit && bit <= xmssMaxLeaves
	//@ invariant leafIdx < bit && 0 <= nextTreeIdx && nextTreeIdx <= curTreeIdx
	for i := 0; i < treeH; {
		if bit > xmssMaxLeaves/2 {
			return uint32(0), uint64(0), false
		}
		if nextTreeIdx%2 == 1 {
			leafIdx += bit
		}
		nextTreeIdx = nextTreeIdx / 2
		bit = bit * 2
		i++
	}
	return leafIdx, nextTreeIdx, true
}

/*@
requires true
ensures  (!validXMSSDimsCore(d) || layer < 0 || layer >= int(d.layers)) ==> !ok
ensures  ok ==> (validXMSSDimsCore(d) && 0 <= layer && layer < int(d.layers))
ensures  ok ==> (int(d.idxBytes)+int(d.n) <= otsLo && otsHi == otsLo+int(d.otsLen)*int(d.n) && authLo == otsHi && authHi == authLo+int(d.treeH)*int(d.n))
ensures  ok ==> (authHi <= int(d.idxBytes)+int(d.n)+int(d.layers)*(int(d.otsLen)*int(d.n)+int(d.treeH)*int(d.n)))
ensures  !ok ==> (otsLo == 0 && otsHi == 0 && authLo == 0 && authHi == 0)
@*/

func xmssLayerSliceBoundsCore(d xmssParamDims, layer int) (otsLo, otsHi, authLo, authHi int, ok bool) {
	if !validXMSSDimsCore(d) || layer < 0 || layer >= int(d.layers) {
		return 0, 0, 0, 0, false
	}
	_, otsBytes, authBytes, layerBytes, sigSize, sizesOK := xmssSizesCore(d)
	if !sizesOK {
		return 0, 0, 0, 0, false
	}
	base := int(d.idxBytes) + int(d.n)
	otsLo = base + layer*layerBytes
	otsHi = otsLo + otsBytes
	authLo = otsHi
	authHi = authLo + authBytes
	if otsLo < base || authHi > sigSize {
		return 0, 0, 0, 0, false
	}
	return otsLo, otsHi, authLo, authHi, true
}

/*@
requires forall i int :: 0 <= i && i < len(dst) ==> acc(&dst[i])
requires acc(r, 1/8)
ensures  forall i int :: 0 <= i && i < len(dst) ==> acc(&dst[i])
ensures  acc(r, 1/8)
ensures  ok == (1 <= idxBytes && idxBytes <= xmssMaxIdxBytes && len(dst) >= idxBytes+xmssN)
ensures  ok ==> (nextOff == idxBytes+xmssN && forall k int :: 0 <= k && k < xmssN ==> dst[idxBytes+k] == r[k])
ensures  !ok ==> nextOff == 0
@*/

func xmssEncodeIdxPrefixCore(dst []byte, idxBytes int, idx uint64, r *[xmssN]byte) (nextOff int, ok bool) {
	if idxBytes < 1 || idxBytes > xmssMaxIdxBytes || len(dst) < idxBytes+xmssN {
		return 0, false
	}
	rem := idx
	//@ invariant -1 <= i && i < idxBytes && len(dst) >= idxBytes+xmssN
	//@ invariant forall j int :: 0 <= j && j < len(dst) ==> acc(&dst[j])
	for i := idxBytes - 1; i >= 0; {
		dst[i] = byte(rem % 256)
		rem = rem / 256
		i--
	}
	//@ invariant 0 <= i && i <= xmssN && 1 <= idxBytes && len(dst) >= idxBytes+xmssN && acc(r, 1/8)
	//@ invariant forall j int :: 0 <= j && j < len(dst) ==> acc(&dst[j])
	//@ invariant forall k int :: 0 <= k && k < i ==> dst[idxBytes+k] == r[k]
	for i := 0; i < xmssN; {
		pos := idxBytes + i
		if pos >= 0 && pos < len(dst) {
			dst[pos] = r[i]
		}
		i++
	}
	return idxBytes + xmssN, true
}

/*@
requires forall j int :: 0 <= j && j < len(sig) ==> acc(&sig[j], 1/8)
ensures  forall j int :: 0 <= j && j < len(sig) ==> acc(&sig[j], 1/8)
ensures  !ok ==> parsed == 0
@*/

func xmssDecodeIdxBytesCore(sig []byte, idxBytes int) (parsed uint64, ok bool) {
	if idxBytes < 1 || idxBytes > len(sig) {
		return uint64(0), false
	}
	//@ invariant 0 <= i && i <= idxBytes && idxBytes <= len(sig)
	//@ invariant forall j int :: 0 <= j && j < len(sig) ==> acc(&sig[j], 1/8)
	for i := 0; i < idxBytes; {
		if parsed > xmssMaxShiftMul256 {
			return uint64(0), false
		}
		parsed = parsed*256 + uint64(sig[i])
		i++
	}
	return parsed, true
}

/*@
requires 1 <= idxBytes && idxBytes+xmssN <= len(sig)
requires forall j int :: 0 <= j && j < len(sig) ==> acc(&sig[j], 1/8)
requires acc(rOut)
ensures  forall j int :: 0 <= j && j < len(sig) ==> acc(&sig[j], 1/8)
ensures  acc(rOut)
ensures  forall k int :: 0 <= k && k < xmssN ==> rOut[k] == sig[idxBytes+k]
@*/

func xmssCopySigRCore(sig []byte, idxBytes int, rOut *[xmssN]byte) {
	//@ invariant 0 <= i && i <= xmssN && 1 <= idxBytes && idxBytes+xmssN <= len(sig) && acc(rOut)
	//@ invariant forall j int :: 0 <= j && j < len(sig) ==> acc(&sig[j], 1/8)
	//@ invariant forall k int :: 0 <= k && k < i ==> rOut[k] == sig[idxBytes+k]
	for i := 0; i < xmssN; {
		pos := idxBytes + i
		if pos >= 0 && pos < len(sig) {
			rOut[i] = sig[pos]
		}
		i++
	}
}

/*@
requires forall i int :: 0 <= i && i < len(sig) ==> acc(&sig[i], 1/8)
requires acc(rOut)
ensures  forall i int :: 0 <= i && i < len(sig) ==> acc(&sig[i], 1/8)
ensures  acc(rOut)
ensures  ok ==> (validXMSSDimsCore(d) && idx < maxSigs && layersOff == int(d.idxBytes)+int(d.n) && layersOff <= len(sig))
ensures  ok ==> (forall k int :: 0 <= k && k < xmssN ==> rOut[k] == sig[int(d.idxBytes)+k])
ensures  !ok ==> (idx == 0 && layersOff == 0)
@*/

func xmssDecodeSigPrefixCore(sig []byte, d xmssParamDims, maxSigs uint64, rOut *[xmssN]byte) (idx uint64, layersOff int, ok bool) {
	_, _, _, _, sigSize, sizesOK := xmssSizesCore(d)
	if !sizesOK || maxSigs == 0 || len(sig) != sigSize {
		return uint64(0), 0, false
	}
	idxBytes := int(d.idxBytes)
	parsed, okIdx := xmssDecodeIdxBytesCore(sig, idxBytes)
	if !okIdx || parsed >= maxSigs {
		return uint64(0), 0, false
	}
	xmssCopySigRCore(sig, idxBytes, rOut)
	return parsed, idxBytes + int(d.n), true
}

/*@
requires forall i int :: 0 <= i && i < len(encoding) ==> acc(&encoding[i], 1/8)
ensures  forall i int :: 0 <= i && i < len(encoding) ==> acc(&encoding[i], 1/8)
ensures  ok == (len(encoding) == xmssPKSize && int(encoding[0])*16777216+int(encoding[1])*65536+int(encoding[2])*256+int(encoding[3]) == int(expectedOID))
@*/

func xmssValidatePKHeaderCore(encoding []byte, expectedOID uint32) (ok bool) {
	if len(encoding) != xmssPKSize {
		return false
	}
	gotOID := uint32(encoding[0])*16777216 + uint32(encoding[1])*65536 + uint32(encoding[2])*256 + uint32(encoding[3])
	return gotOID == expectedOID
}
