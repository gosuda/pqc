package aegis256

// Layer 1 Gobra-subset cleanroom RFC 10032 AEGIS-256 core:
// key/nonce/tag/AD/plaintext length and bit-length validation, 6-block state
// slot invariants, 16-byte block-splitting plans, full/partial/last-block copy
// and zero-padding bounds, and fail-closed tag comparison policy. Free of
// imports, locks, syscalls, clear(), range loops, and heap allocations.

const (
	// KeySize is the AEGIS-256 key size in bytes.
	KeySize = 32
	// NonceSize is the AEGIS-256 nonce size in bytes.
	NonceSize = 32
	// TagSize128 is the 128-bit authentication tag size in bytes.
	TagSize128 = 16
	// TagSize256 is the 256-bit authentication tag size in bytes.
	TagSize256 = 32

	aegisBlockSize          = 16
	aegisStateBlocks        = 6
	maxRFC10032Bytes int64  = 2305843009213693951  // 2^61 - 1
	maxRFC10032Bits  uint64 = 18446744073709551608 // (2^61 - 1) * 8
)

type aegisBlockPlan struct {
	fullBlocks int64
	remBytes   int32
}

type aegisPlanRequest struct {
	keyLen   int32
	nonceLen int32
	tagSize  int32
	adLen    int64
	msgLen   int64
}

type aegisAEADPlan struct {
	adBits        uint64
	msgBits       uint64
	adFullBlocks  int64
	msgFullBlocks int64
	adRem         int32
	msgRem        int32
	tagSize       int32
	stateBlocks   int32
}

/*@
pure
decreases
@*/

func validAEGISKeyNonceLens(keyLen, nonceLen int) bool {
	return keyLen == KeySize && nonceLen == NonceSize
}

/*@
pure
decreases
@*/

func validAEGISTagSize(tagSize int) bool {
	return tagSize == TagSize128 || tagSize == TagSize256
}

/*@
pure
decreases
@*/

func validAEGISStateSlot(idx int) bool {
	return 0 <= idx && idx < aegisStateBlocks
}

/*@
pure
decreases
@*/

func validAEGISStateLayout() bool {
	return validAEGISStateSlot(0) &&
		validAEGISStateSlot(1) &&
		validAEGISStateSlot(2) &&
		validAEGISStateSlot(3) &&
		validAEGISStateSlot(4) &&
		validAEGISStateSlot(5)
}

/*@
requires true
ensures  ok == (0 <= byteLen && byteLen <= maxRFC10032Bytes)
ensures  ok ==> 0 <= bitLen && bitLen == uint64(byteLen)*8 && bitLen <= maxRFC10032Bits
ensures  !ok ==> bitLen == 0
@*/

func aegisCheckedBitLength(byteLen int64) (bitLen uint64, ok bool) {
	if byteLen < 0 || byteLen > maxRFC10032Bytes {
		return 0, false
	}
	return uint64(byteLen) * 8, true
}

/*@
requires true
ensures  ok == (0 <= base && 0 <= delta && 0 <= maxAllowed && base <= maxAllowed && delta <= maxAllowed-base)
ensures  ok ==> total == base+delta && base <= total && total <= maxAllowed
ensures  !ok ==> total == 0
@*/

func aegisCheckedAddLen(base, delta, maxAllowed int) (total int, ok bool) {
	if base < 0 || delta < 0 || maxAllowed < 0 || base > maxAllowed || delta > maxAllowed-base {
		return 0, false
	}
	return base + delta, true
}

/*@
requires true
ensures  ok == (0 <= byteLen && byteLen <= maxRFC10032Bytes)
ensures  ok ==> 0 <= plan.fullBlocks && 0 <= plan.remBytes && plan.remBytes < aegisBlockSize
ensures  ok ==> plan.fullBlocks*aegisBlockSize + int64(plan.remBytes) == byteLen
ensures  !ok ==> plan.fullBlocks == 0 && plan.remBytes == 0
@*/

func aegisComputeBlockPlan(byteLen int64) (plan aegisBlockPlan, ok bool) {
	if byteLen < 0 || byteLen > maxRFC10032Bytes {
		return aegisBlockPlan{}, false
	}
	full := byteLen / aegisBlockSize
	rem := byteLen % aegisBlockSize
	return aegisBlockPlan{
		fullBlocks: full,
		remBytes:   int32(rem),
	}, true
}

/*@
requires true
ensures  ok == (validAEGISKeyNonceLens(int(req.keyLen), int(req.nonceLen)) && validAEGISTagSize(int(req.tagSize)) && validAEGISStateLayout() && 0 <= req.adLen && req.adLen <= maxRFC10032Bytes && 0 <= req.msgLen && req.msgLen <= maxRFC10032Bytes)
ensures  ok ==> plan.stateBlocks == aegisStateBlocks && plan.tagSize == req.tagSize
ensures  ok ==> plan.adBits == uint64(req.adLen)*8 && plan.msgBits == uint64(req.msgLen)*8
ensures  ok ==> 0 <= plan.adFullBlocks && 0 <= plan.adRem && plan.adRem < aegisBlockSize && plan.adFullBlocks*aegisBlockSize+int64(plan.adRem) == req.adLen
ensures  ok ==> 0 <= plan.msgFullBlocks && 0 <= plan.msgRem && plan.msgRem < aegisBlockSize && plan.msgFullBlocks*aegisBlockSize+int64(plan.msgRem) == req.msgLen
@*/

func aegisPrepareAEADPlan(req aegisPlanRequest) (plan aegisAEADPlan, ok bool) {
	if !validAEGISKeyNonceLens(int(req.keyLen), int(req.nonceLen)) || !validAEGISTagSize(int(req.tagSize)) || !validAEGISStateLayout() {
		return aegisAEADPlan{}, false
	}
	adBits, okADBits := aegisCheckedBitLength(req.adLen)
	msgBits, okMsgBits := aegisCheckedBitLength(req.msgLen)
	adPlan, okADPlan := aegisComputeBlockPlan(req.adLen)
	msgPlan, okMsgPlan := aegisComputeBlockPlan(req.msgLen)
	if !okADBits || !okMsgBits || !okADPlan || !okMsgPlan {
		return aegisAEADPlan{}, false
	}
	return aegisAEADPlan{
		adBits:        adBits,
		msgBits:       msgBits,
		adFullBlocks:  adPlan.fullBlocks,
		msgFullBlocks: msgPlan.fullBlocks,
		adRem:         adPlan.remBytes,
		msgRem:        msgPlan.remBytes,
		tagSize:       req.tagSize,
		stateBlocks:   aegisStateBlocks,
	}, true
}

/*@
requires true
ensures  ok == (validAEGISTagSize(tagSize) && ctTagLen >= int64(tagSize) && ctTagLen-int64(tagSize) <= maxRFC10032Bytes)
ensures  ok ==> 0 <= ctLen && ctLen <= maxRFC10032Bytes && tagOff == ctLen && tagOff+int64(tagSize) == ctTagLen
ensures  !ok ==> ctLen == 0 && tagOff == 0
@*/

func aegisOpenSplitBounds(ctTagLen int64, tagSize int) (ctLen, tagOff int64, ok bool) {
	if !validAEGISTagSize(tagSize) || ctTagLen < int64(tagSize) {
		return 0, 0, false
	}
	cLen := ctTagLen - int64(tagSize)
	if cLen > maxRFC10032Bytes {
		return 0, 0, false
	}
	return cLen, cLen, true
}

/*@
requires acc(dst)
requires forall k int :: 0 <= k && k < len(src) ==> acc(&src[k], 1/4)
ensures  acc(dst)
ensures  forall k int :: 0 <= k && k < len(src) ==> acc(&src[k], 1/4)
ensures  ok == (len(src) >= aegisBlockSize)
ensures  ok ==> forall i int :: 0 <= i && i < aegisBlockSize ==> dst[i] == src[i]
@*/

func aegisCopyFullBlock(dst *[aegisBlockSize]byte, src []byte) (ok bool) {
	if len(src) < aegisBlockSize {
		return false
	}
	//@ invariant 0 <= i && i <= aegisBlockSize && len(src) >= aegisBlockSize && acc(dst)
	//@ invariant forall k int :: 0 <= k && k < len(src) ==> acc(&src[k], 1/4)
	//@ invariant forall k int :: 0 <= k && k < i ==> dst[k] == src[k]
	for i := 0; i < aegisBlockSize; {
		dst[i] = src[i]
		i++
	}
	return true
}

/*@
requires acc(dst)
requires forall k int :: 0 <= k && k < len(src) ==> acc(&src[k], 1/4)
ensures  acc(dst)
ensures  forall k int :: 0 <= k && k < len(src) ==> acc(&src[k], 1/4)
ensures  ok == (len(src) < aegisBlockSize)
ensures  ok ==> forall i int :: 0 <= i && i < len(src) ==> dst[i] == src[i]
ensures  ok ==> forall i int :: len(src) <= i && i < aegisBlockSize ==> dst[i] == 0
@*/

func aegisPadLastBlock(dst *[aegisBlockSize]byte, src []byte) (ok bool) {
	rem := len(src)
	if rem >= aegisBlockSize {
		return false
	}
	//@ invariant 0 <= i && i <= rem && 0 <= rem && rem == len(src) && rem < aegisBlockSize && acc(dst)
	//@ invariant forall k int :: 0 <= k && k < len(src) ==> acc(&src[k], 1/4)
	//@ invariant forall k int :: 0 <= k && k < i ==> dst[k] == src[k]
	for i := 0; i < rem; {
		dst[i] = src[i]
		i++
	}
	//@ invariant rem <= j && j <= aegisBlockSize && 0 <= rem && rem == len(src) && rem < aegisBlockSize && acc(dst)
	//@ invariant forall k int :: 0 <= k && k < len(src) ==> acc(&src[k], 1/4)
	//@ invariant forall k int :: 0 <= k && k < rem ==> dst[k] == src[k]
	//@ invariant forall k int :: rem <= k && k < j ==> dst[k] == 0
	for j := rem; j < aegisBlockSize; {
		dst[j] = 0
		j++
	}
	return true
}

/*@
requires acc(src, 1/4)
requires forall k int :: 0 <= k && k < len(dst) ==> acc(&dst[k])
ensures  acc(src, 1/4)
ensures  forall k int :: 0 <= k && k < len(dst) ==> acc(&dst[k])
ensures  ok == (0 <= count && count <= aegisBlockSize && count <= len(dst))
ensures  ok ==> forall i int :: 0 <= i && i < count ==> dst[i] == src[i]
@*/

func aegisWriteBlock(dst []byte, src *[aegisBlockSize]byte, count int) (ok bool) {
	if count < 0 || count > aegisBlockSize || count > len(dst) {
		return false
	}
	//@ invariant 0 <= i && i <= count && 0 <= count && count <= aegisBlockSize && count <= len(dst) && acc(src, 1/4)
	//@ invariant forall k int :: 0 <= k && k < len(dst) ==> acc(&dst[k])
	//@ invariant forall k int :: 0 <= k && k < i ==> dst[k] == src[k]
	for i := 0; i < count; {
		dst[i] = src[i]
		i++
	}
	return true
}

/*@
requires acc(blk)
ensures  acc(blk)
ensures  ok == (0 <= rem && rem < aegisBlockSize)
ensures  ok ==> forall i int :: 0 <= i && i < rem ==> blk[i] == old(blk[i])
ensures  ok ==> forall i int :: rem <= i && i < aegisBlockSize ==> blk[i] == 0
ensures  !ok ==> forall i int :: 0 <= i && i < aegisBlockSize ==> blk[i] == old(blk[i])
@*/

func aegisZeroPadTail(blk *[aegisBlockSize]byte, rem int) (ok bool) {
	if rem < 0 || rem >= aegisBlockSize {
		return false
	}
	//@ invariant rem <= i && i <= aegisBlockSize && 0 <= rem && rem < aegisBlockSize && acc(blk)
	//@ invariant forall k int :: 0 <= k && k < rem ==> blk[k] == old(blk[k])
	//@ invariant forall k int :: rem <= k && k < i ==> blk[k] == 0
	for i := rem; i < aegisBlockSize; {
		blk[i] = 0
		i++
	}
	return true
}

/*@
requires acc(dst)
requires forall k int :: 0 <= k && k < len(tagSlice) ==> acc(&tagSlice[k], 1/4)
ensures  acc(dst)
ensures  forall k int :: 0 <= k && k < len(tagSlice) ==> acc(&tagSlice[k], 1/4)
ensures  ok == (len(tagSlice) == TagSize256)
ensures  ok ==> forall i int :: 0 <= i && i < TagSize256 ==> dst[i] == tagSlice[i]
@*/

func aegisExtractTag256(dst *[TagSize256]byte, tagSlice []byte) (ok bool) {
	if len(tagSlice) != TagSize256 {
		return false
	}
	//@ invariant 0 <= i && i <= TagSize256 && len(tagSlice) == TagSize256 && acc(dst)
	//@ invariant forall k int :: 0 <= k && k < len(tagSlice) ==> acc(&tagSlice[k], 1/4)
	//@ invariant forall k int :: 0 <= k && k < i ==> dst[k] == tagSlice[k]
	for i := 0; i < TagSize256; {
		dst[i] = tagSlice[i]
		i++
	}
	return true
}

/*@
requires true
ensures  tagEq == 1 ==> (accept && !zeroizePT)
ensures  tagEq != 1 ==> (!accept && zeroizePT)
@*/

func aegisOpenTagDecision(tagEq uint8) (accept, zeroizePT bool) {
	if tagEq != 1 {
		return false, true
	}
	return true, false
}
