package lms

// Layer 1 Gobra-verified RFC 8554 / SP 800-208 LMS and HSS core:
// parameter dimension validation, PK/signature size bounds, LMOTS digit/checksum/chain
// verification spans, Merkle tree buffer/node/auth-path step bounds, and single-tree/HSS
// signature framing layouts. Free of imports, locks, syscalls, clear(), range loops, and
// heap allocations.

const (
	lmsMaxM              = 32
	lmsMaxP              = 67
	lmsMaxH              = 25
	lmsMaxLevels         = 8
	lmsMaxLeaves         = 33554432
	lmsMaxTreeBytes      = 2147483647
	lmsPKFixedHeaderSize = 24
)

type lmsParamDims struct {
	lmsType uint32
	otsType uint32
	levels  int32
	m       int32
	h       int32
	w       int32
	p       int32
	ls      int32
}

/*@
pure
decreases
@*/

func validLMSHashMCore(m int) bool {
	return m == 24 || m == 32
}

/*@
pure
decreases
@*/

func validLMSWinternitzWCore(w int) bool {
	return w == 1 || w == 2 || w == 4 || w == 8
}

/*@
requires true
ensures  w == 1 ==> epb == 8
ensures  w == 2 ==> epb == 4
ensures  w == 4 ==> epb == 2
ensures  w == 8 ==> epb == 1
ensures  validLMSWinternitzWCore(w) ==> (1 <= epb && epb <= 8)
ensures  !validLMSWinternitzWCore(w) ==> epb == 0
@*/

func lmsElemsPerByteCore(w int) (epb int) {
	if w == 1 {
		return 8
	}
	if w == 2 {
		return 4
	}
	if w == 4 {
		return 2
	}
	if w == 8 {
		return 1
	}
	return 0
}

/*@
requires true
ensures  w == 1 ==> maxD == 1
ensures  w == 2 ==> maxD == 3
ensures  w == 4 ==> maxD == 15
ensures  w == 8 ==> maxD == 255
ensures  validLMSWinternitzWCore(w) ==> (1 <= maxD && maxD <= 255)
ensures  !validLMSWinternitzWCore(w) ==> maxD == 0
@*/

func lmsMaxDigitCore(w int) (maxD int) {
	if w == 1 {
		return 1
	}
	if w == 2 {
		return 3
	}
	if w == 4 {
		return 15
	}
	if w == 8 {
		return 255
	}
	return 0
}

/*@
pure
decreases
@*/

func validLMSHashAndTreeCore(d lmsParamDims) bool {
	return validLMSHashMCore(int(d.m)) &&
		1 <= d.h && d.h <= lmsMaxH &&
		1 <= d.levels && d.levels <= lmsMaxLevels &&
		int(d.h)*int(d.levels) <= 63
}

/*@
pure
decreases
@*/

func validLMSOTSDimsCore(d lmsParamDims) bool {
	return d.lmsType > 0 && d.otsType > 0 &&
		validLMSWinternitzWCore(int(d.w)) &&
		1 <= d.p && d.p <= lmsMaxP &&
		0 <= d.ls && d.ls <= 15
}

/*@
pure
decreases
@*/

func validLMSDimsCore(d lmsParamDims) bool {
	return validLMSHashAndTreeCore(d) && validLMSOTSDimsCore(d)
}

/*@
requires true
ensures  ok == validLMSDimsCore(d)
ensures  ok ==> (singlePKSize == lmsPKFixedHeaderSize+int(d.m) && singleSigSize == 12+int(d.m)+int(d.p)*int(d.m)+int(d.h)*int(d.m))
ensures  ok ==> (d.levels == 1 ==> (pkSize == singlePKSize && fullSigSize == singleSigSize))
ensures  ok ==> (d.levels > 1 ==> (pkSize == 4+singlePKSize && fullSigSize == 4+(int(d.levels)-1)*(singleSigSize+singlePKSize)+singleSigSize))
ensures  ok ==> (pkSize > 0 && singlePKSize > 0 && singleSigSize > 0 && fullSigSize > 0)
ensures  !ok ==> (pkSize == 0 && singlePKSize == 0 && singleSigSize == 0 && fullSigSize == 0)
@*/

func lmsSizesCore(d lmsParamDims) (pkSize, singlePKSize, singleSigSize, fullSigSize int, ok bool) {
	if !validLMSDimsCore(d) {
		return 0, 0, 0, 0, false
	}
	m := int(d.m)
	h := int(d.h)
	p := int(d.p)
	levels := int(d.levels)
	singlePKSize = lmsPKFixedHeaderSize + m
	singleSigSize = 4 + (4 + m + p*m) + 4 + h*m
	if levels == 1 {
		return singlePKSize, singlePKSize, singleSigSize, singleSigSize, true
	}
	pkSize = 4 + singlePKSize
	fullSigSize = 4 + (levels-1)*(singleSigSize+singlePKSize) + singleSigSize
	return pkSize, singlePKSize, singleSigSize, fullSigSize, true
}

/*@
requires 0 <= b && b <= 255 && 0 <= lane && lane < 8
ensures  0 <= digit && digit <= 1
@*/

func lmsExtractW1DigitCore(b, lane int) (digit int) {
	v := b
	shift := 7 - lane
	//@ invariant 0 <= i && i <= shift && 0 <= v && v <= 255
	for i := 0; i < shift; {
		v = v / 2
		i++
	}
	return v % 2
}

/*@
requires 0 <= b && b <= 255 && 0 <= lane && lane < 4
ensures  0 <= digit && digit <= 3
@*/

func lmsExtractW2DigitCore(b, lane int) (digit int) {
	v := b
	shift := 3 - lane
	//@ invariant 0 <= i && i <= shift && 0 <= v && v <= 255
	for i := 0; i < shift; {
		v = v / 4
		i++
	}
	return v % 4
}

/*@
requires 0 <= b && b <= 255 && validLMSWinternitzWCore(w) && 0 <= lane && lane < 8
requires w == 4 ==> lane < 2
requires w == 2 ==> lane < 4
ensures  0 <= int(digit) && int(digit) <= 255
ensures  w == 1 ==> int(digit) <= 1
ensures  w == 2 ==> int(digit) <= 3
ensures  w == 4 ==> int(digit) <= 15
@*/

func lmsExtractByteDigitCore(b, lane, w int) (digit uint32) {
	if w == 8 {
		return uint32(b) //nolint:gosec // b in [0, 255]
	}
	if w == 4 {
		if lane == 0 {
			return uint32(b / 16) //nolint:gosec // nibble in [0, 15]
		}
		return uint32(b % 16) //nolint:gosec // nibble in [0, 15]
	}
	if w == 2 {
		return uint32(lmsExtractW2DigitCore(b, lane)) //nolint:gosec // 2-bit digit in [0, 3]
	}
	return uint32(lmsExtractW1DigitCore(b, lane)) //nolint:gosec // 1-bit digit in [0, 1]
}

/*@
requires true
ensures  ok == (idx >= 0 && validLMSWinternitzWCore(w))
ensures  ok ==> (0 <= byteIdx && 0 <= lane && lane < 8)
ensures  (ok && w == 8) ==> (byteIdx == idx && lane == 0)
ensures  (ok && w == 4) ==> (byteIdx == idx/2 && lane == idx%2 && lane < 2)
ensures  (ok && w == 2) ==> (byteIdx == idx/4 && lane == idx%4 && lane < 4)
ensures  (ok && w == 1) ==> (byteIdx == idx/8 && lane == idx%8 && lane < 8)
ensures  !ok ==> (byteIdx == 0 && lane == 0)
@*/

func lmsIndexSplitCore(idx, w int) (byteIdx, lane int, ok bool) {
	if idx < 0 {
		return 0, 0, false
	}
	if w == 8 {
		return idx, 0, true
	}
	if w == 4 {
		return idx / 2, idx % 2, true
	}
	if w == 2 {
		return idx / 4, idx % 4, true
	}
	if w == 1 {
		return idx / 8, idx % 8, true
	}
	return 0, 0, false
}

/*@
requires forall k int :: 0 <= k && k < len(s) ==> acc(&s[k], 1/8)
ensures  forall k int :: 0 <= k && k < len(s) ==> acc(&s[k], 1/8)
ensures  ok ==> (validLMSWinternitzWCore(w) && idx >= 0 && 0 <= int(digit) && int(digit) <= 255)
ensures  (ok && w == 1) ==> int(digit) <= 1
ensures  (ok && w == 2) ==> int(digit) <= 3
ensures  (ok && w == 4) ==> int(digit) <= 15
ensures  !ok ==> digit == 0
@*/

func lmsCoefCore(s []byte, idx, w int) (digit uint32, ok bool) {
	byteIdx, lane, splitOK := lmsIndexSplitCore(idx, w)
	if !splitOK || byteIdx < 0 || byteIdx >= len(s) {
		return uint32(0), false
	}
	b := int(s[byteIdx])
	if b < 0 || b > 255 {
		return uint32(0), false
	}
	return lmsExtractByteDigitCore(b, lane, w), true
}

type lmsSigLayoutQuery struct {
	sigLen int32
	pkLen  int32
	q      uint32
	leaves int32
}

/*@
pure
decreases
@*/

func validLMSChecksumInputsCore(m, w, ls, qLen int) bool {
	return validLMSHashMCore(m) && validLMSWinternitzWCore(w) && 0 <= ls && ls <= 15 && qLen >= m
}

/*@
requires 0 <= sum && 0 <= ls && ls <= 15
ensures  0 <= int(csum) && int(csum) < 65536
@*/

func lmsScaleChecksumCore(sum, ls int) (csum uint16) {
	res := sum % 65536
	//@ invariant 0 <= k && k <= ls && 0 <= res && res < 65536
	for k := 0; k < ls; {
		res = (res * 2) % 65536
		k++
	}
	return uint16(res) //nolint:gosec // res in [0, 65535]
}

/*@
requires forall k int :: 0 <= k && k < len(q) ==> acc(&q[k], 1/8)
ensures  forall k int :: 0 <= k && k < len(q) ==> acc(&q[k], 1/8)
ensures  ok == validLMSChecksumInputsCore(m, w, ls, len(q))
ensures  !ok ==> csum == 0
@*/

func lmsChecksumCore(q []byte, m, w, ls int) (csum uint16, ok bool) {
	if !validLMSChecksumInputsCore(m, w, ls, len(q)) {
		return uint16(0), false
	}
	epb := lmsElemsPerByteCore(w)
	u := m * epb
	maxD := lmsMaxDigitCore(w)
	sum := 0
	//@ invariant 0 <= i && i <= u && 0 <= sum && sum <= i*maxD
	//@ invariant forall k int :: 0 <= k && k < len(q) ==> acc(&q[k], 1/8)
	for i := 0; i < u; {
		d, dok := lmsCoefCore(q, i, w)
		if dok && int(d) <= maxD {
			sum += maxD - int(d)
		}
		i++
	}
	return lmsScaleChecksumCore(sum, ls), true
}

/*@
requires true
ensures  ok ==> (validLMSWinternitzWCore(w) && 0 <= digit && digit <= 255 && start == digit && remSteps >= 0)
ensures  (ok && w == 1) ==> (digit <= 1 && remSteps == 1-digit && start+remSteps == 1)
ensures  (ok && w == 2) ==> (digit <= 3 && remSteps == 3-digit && start+remSteps == 3)
ensures  (ok && w == 4) ==> (digit <= 15 && remSteps == 15-digit && start+remSteps == 15)
ensures  (ok && w == 8) ==> (digit <= 255 && remSteps == 255-digit && start+remSteps == 255)
ensures  !ok ==> (start == 0 && remSteps == 0)
@*/

func lmsChainVerifySpanCore(digit, w int) (start, remSteps int, ok bool) {
	if !validLMSWinternitzWCore(w) {
		return 0, 0, false
	}
	maxD := lmsMaxDigitCore(w)
	if digit < 0 || digit > maxD {
		return 0, 0, false
	}
	return digit, maxD - digit, true
}

/*@
requires true
ensures  ok ==> (1 <= h && h <= lmsMaxH && validLMSHashMCore(m))
ensures  ok ==> (2 <= leaves && leaves <= lmsMaxLeaves && totalBytes == 2*leaves*m && 0 < totalBytes && totalBytes <= lmsMaxTreeBytes)
ensures  !ok ==> (leaves == 0 && totalBytes == 0)
@*/

func lmsTreeBufferBytesCore(h, m int) (leaves, totalBytes int, ok bool) {
	if h < 1 || h > lmsMaxH || !validLMSHashMCore(m) {
		return 0, 0, false
	}
	leaves = 1
	//@ invariant 0 <= i && i <= h && 1 <= leaves && leaves <= lmsMaxLeaves
	//@ invariant i >= 1 ==> leaves >= 2
	for i := 0; i < h; {
		if leaves > lmsMaxLeaves/2 {
			return 0, 0, false
		}
		leaves = leaves * 2
		i++
	}
	if m == 32 && leaves > lmsMaxTreeBytes/64 {
		return 0, 0, false
	}
	return leaves, 2 * leaves * m, true
}

/*@
requires validLMSHashMCore(m) && nodeLen >= m
ensures  0 <= limit && limit*m <= nodeLen-m
@*/

func lmsNodeLimitCore(nodeLen, m int) (limit int) {
	if m == 32 {
		return (nodeLen - 32) / 32
	}
	return (nodeLen - 24) / 24
}

/*@
requires true
ensures  ok ==> (validLMSHashMCore(m) && 0 < m && m <= lmsMaxM && idx >= 0 && 0 <= lo && hi == lo+m && hi <= nodeLen && lo == idx*m)
ensures  !ok ==> (lo == 0 && hi == 0)
@*/

func lmsNodeSliceBoundsCore(nodeLen, idx, m int) (lo, hi int, ok bool) {
	if !validLMSHashMCore(m) || idx < 0 || nodeLen < m {
		return 0, 0, false
	}
	if idx > lmsNodeLimitCore(nodeLen, m) {
		return 0, 0, false
	}
	lo = idx * m
	hi = lo + m
	if lo < 0 || hi < lo || hi > nodeLen {
		return 0, 0, false
	}
	return lo, hi, true
}

/*@
requires true
ensures  ok == (2 <= nodeIdx && 2 <= leaves && leaves <= lmsMaxLeaves && nodeIdx < uint32(2*leaves))
ensures  ok ==> (1 <= parent && parent == nodeIdx/2 && parent < nodeIdx)
ensures  ok ==> (2 <= sibling && sibling < uint32(2*leaves))
ensures  ok ==> (isRight ==> sibling == nodeIdx-1)
ensures  ok ==> (!isRight ==> sibling == nodeIdx+1)
ensures  !ok ==> (sibling == 0 && parent == 0 && !isRight)
@*/

func lmsAuthStepCore(nodeIdx uint32, leaves int) (sibling, parent uint32, isRight bool, ok bool) {
	if leaves < 2 || leaves > lmsMaxLeaves || nodeIdx < 2 || nodeIdx >= uint32(2*leaves) {
		return uint32(0), uint32(0), false, false
	}
	parent = nodeIdx / 2
	if nodeIdx%2 == 1 {
		return nodeIdx - 1, parent, true, true
	}
	return nodeIdx + 1, parent, false, true
}

/*@
requires true
ensures  ok ==> (validLMSDimsCore(d) && int(qry.pkLen) == lmsPKFixedHeaderSize+int(d.m) && int(qry.sigLen) == 12+int(d.m)+int(d.p)*int(d.m)+int(d.h)*int(d.m))
ensures  ok ==> (2 <= qry.leaves && qry.leaves <= lmsMaxLeaves && qry.q < uint32(qry.leaves))
ensures  ok ==> (cOff == 8 && otsOff == cOff+int(d.m) && otsEnd == otsOff+int(d.p)*int(d.m) && lmsTypeOff == otsEnd && authOff == lmsTypeOff+4 && authEnd == authOff+int(d.h)*int(d.m) && authEnd == int(qry.sigLen))
ensures  !ok ==> (cOff == 0 && otsOff == 0 && otsEnd == 0 && lmsTypeOff == 0 && authOff == 0 && authEnd == 0)
@*/

func lmsSingleTreeSigLayoutCore(d lmsParamDims, qry lmsSigLayoutQuery) (cOff, otsOff, otsEnd, lmsTypeOff, authOff, authEnd int, ok bool) {
	if !validLMSDimsCore(d) || qry.leaves < 2 || qry.leaves > lmsMaxLeaves || qry.q >= uint32(qry.leaves) {
		return 0, 0, 0, 0, 0, 0, false
	}
	_, singlePK, singleSig, _, sizesOK := lmsSizesCore(d)
	if !sizesOK || int(qry.pkLen) != singlePK || int(qry.sigLen) != singleSig {
		return 0, 0, 0, 0, 0, 0, false
	}
	m := int(d.m)
	cOff = 8
	otsOff = cOff + m
	otsEnd = otsOff + int(d.p)*m
	lmsTypeOff = otsEnd
	authOff = lmsTypeOff + 4
	authEnd = authOff + int(d.h)*m
	return cOff, otsOff, otsEnd, lmsTypeOff, authOff, authEnd, true
}

/*@
requires true
ensures  (!validLMSDimsCore(d) || d.levels <= 1 || level < 0 || level >= int(d.levels)-1) ==> !ok
ensures  ok ==> (validLMSDimsCore(d) && d.levels > 1 && 0 <= level && level < int(d.levels)-1)
ensures  ok ==> (4 <= sigLo && sigHi == sigLo+(12+int(d.m)+int(d.p)*int(d.m)+int(d.h)*int(d.m)) && pkLo == sigHi && pkHi == pkLo+(lmsPKFixedHeaderSize+int(d.m)))
ensures  ok ==> (pkHi+(12+int(d.m)+int(d.p)*int(d.m)+int(d.h)*int(d.m)) <= 4+(int(d.levels)-1)*((12+int(d.m)+int(d.p)*int(d.m)+int(d.h)*int(d.m))+(lmsPKFixedHeaderSize+int(d.m)))+(12+int(d.m)+int(d.p)*int(d.m)+int(d.h)*int(d.m)))
ensures  !ok ==> (sigLo == 0 && sigHi == 0 && pkLo == 0 && pkHi == 0)
@*/

func lmsHSSLevelBoundsCore(d lmsParamDims, level int) (sigLo, sigHi, pkLo, pkHi int, ok bool) {
	if !validLMSDimsCore(d) || d.levels <= 1 || level < 0 || level >= int(d.levels)-1 {
		return 0, 0, 0, 0, false
	}
	_, singlePK, singleSig, fullSig, sizesOK := lmsSizesCore(d)
	if !sizesOK {
		return 0, 0, 0, 0, false
	}
	stride := singleSig + singlePK
	sigLo = 4 + level*stride
	sigHi = sigLo + singleSig
	pkLo = sigHi
	pkHi = pkLo + singlePK
	if sigLo < 4 || pkHi+singleSig > fullSig {
		return 0, 0, 0, 0, false
	}
	return sigLo, sigHi, pkLo, pkHi, true
}

/*@
requires forall k int :: 0 <= k && k < len(b) ==> acc(&b[k], 1/8)
ensures  forall k int :: 0 <= k && k < len(b) ==> acc(&b[k], 1/8)
ensures  forall k int :: 0 <= k && k < len(b) ==> b[k] == old(b[k])
ensures  ok == (0 <= idx && idx < len(b))
ensures  ok ==> v == b[idx]
ensures  !ok ==> v == 0
@*/

func lmsReadByteCore(b []byte, idx int) (v byte, ok bool) {
	if idx < 0 || idx >= len(b) {
		return byte(0), false
	}
	return b[idx], true
}

/*@
requires forall k int :: 0 <= k && k < len(b) ==> acc(&b[k], 1/8)
ensures  forall k int :: 0 <= k && k < len(b) ==> acc(&b[k], 1/8)
ensures  ok == (0 <= off && off <= len(b)-4)
ensures  ok ==> (int(val) == int(b[off])*16777216+int(b[off+1])*65536+int(b[off+2])*256+int(b[off+3]))
ensures  !ok ==> val == 0
@*/

func lmsReadU32BECore(b []byte, off int) (val uint32, ok bool) {
	if off < 0 || off > len(b)-4 {
		return uint32(0), false
	}
	b0, ok0 := lmsReadByteCore(b, off)
	b1, ok1 := lmsReadByteCore(b, off+1)
	b2, ok2 := lmsReadByteCore(b, off+2)
	b3, ok3 := lmsReadByteCore(b, off+3)
	if !ok0 || !ok1 || !ok2 || !ok3 {
		return uint32(0), false
	}
	val = uint32(b0)*16777216 + uint32(b1)*65536 + uint32(b2)*256 + uint32(b3)
	return val, true
}
