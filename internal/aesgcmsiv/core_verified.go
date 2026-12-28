package aesgcmsiv

// Layer 1 Gobra-subset cleanroom RFC 8452 AES-256-GCM-SIV core:
// key/nonce/tag/message size limit bounds, POLYVAL 16-byte block-splitting and
// zero-padding bounds, RFC 8452 length-block encoding bounds, KDF subkey block
// layout, tag preimage masking, 32-bit LE counter block layout and wrap-safe
// increment, and fail-closed tag comparison policy. Free of imports, locks,
// syscalls, clear(), range loops, and heap allocations.

const (
	// KeySize is the AES-256-GCM-SIV key size in bytes.
	KeySize = 32
	// NonceSize is the AES-256-GCM-SIV nonce size in bytes.
	NonceSize = 12
	// TagSize is the AES-256-GCM-SIV authentication tag size in bytes.
	TagSize = 16

	gcmsivBlockSize           = 16
	gcmsivSubKeyBlocks        = 6
	gcmsivSubKeyBytes         = 48
	maxRFC8452Bytes    int64  = 68719476736  // 2^36
	maxRFC8452Bits     uint64 = 549755813888 // 2^39
)

type gcmsivBlockPlan struct {
	fullBlocks int64
	remBytes   int32
}

/*@
pure
decreases
@*/

func validGCMSIVParams(keyLen, nonceLen, tagLen int) bool {
	return keyLen == KeySize && nonceLen == NonceSize && tagLen == TagSize
}

/*@
requires true
ensures  ok == (0 <= byteLen && byteLen <= maxRFC8452Bytes)
ensures  ok ==> 0 <= bitLen && bitLen == uint64(byteLen)*8 && bitLen <= maxRFC8452Bits
ensures  !ok ==> bitLen == 0
@*/

func gcmsivCheckedByteLen(byteLen int64) (bitLen uint64, ok bool) {
	if byteLen < 0 || byteLen > maxRFC8452Bytes {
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

func gcmsivCheckedAddLen(base, delta, maxAllowed int) (total int, ok bool) {
	if base < 0 || delta < 0 || maxAllowed < 0 || base > maxAllowed || delta > maxAllowed-base {
		return 0, false
	}
	return base + delta, true
}

/*@
requires true
ensures  ok == (ctTagLen >= TagSize && ctTagLen-TagSize <= maxRFC8452Bytes)
ensures  ok ==> 0 <= ctLen && ctLen <= maxRFC8452Bytes && tagOff == ctLen && tagOff+TagSize == ctTagLen
ensures  !ok ==> ctLen == 0 && tagOff == 0
@*/

func gcmsivOpenSplitBounds(ctTagLen int64) (ctLen, tagOff int64, ok bool) {
	if ctTagLen < TagSize {
		return 0, 0, false
	}
	cLen := ctTagLen - TagSize
	if cLen > maxRFC8452Bytes {
		return 0, 0, false
	}
	return cLen, cLen, true
}

/*@
requires true
ensures  ok == (0 <= byteLen && byteLen <= maxRFC8452Bytes)
ensures  ok ==> 0 <= plan.fullBlocks && 0 <= plan.remBytes && plan.remBytes < gcmsivBlockSize
ensures  ok ==> plan.fullBlocks*gcmsivBlockSize + int64(plan.remBytes) == byteLen
ensures  !ok ==> plan.fullBlocks == 0 && plan.remBytes == 0
@*/

func gcmsivComputeBlockPlan(byteLen int64) (plan gcmsivBlockPlan, ok bool) {
	if byteLen < 0 || byteLen > maxRFC8452Bytes {
		return gcmsivBlockPlan{}, false
	}
	full := byteLen / gcmsivBlockSize
	rem := byteLen % gcmsivBlockSize
	return gcmsivBlockPlan{
		fullBlocks: full,
		remBytes:   int32(rem),
	}, true
}

/*@
requires acc(dst)
requires forall k int :: 0 <= k && k < len(src) ==> acc(&src[k], 1/4)
ensures  acc(dst)
ensures  forall k int :: 0 <= k && k < len(src) ==> acc(&src[k], 1/4)
ensures  ok == (len(src) >= gcmsivBlockSize)
ensures  ok ==> forall i int :: 0 <= i && i < gcmsivBlockSize ==> dst[i] == src[i]
@*/

func gcmsivCopyFullBlock(dst *[gcmsivBlockSize]byte, src []byte) (ok bool) {
	if len(src) < gcmsivBlockSize {
		return false
	}
	//@ invariant 0 <= i && i <= gcmsivBlockSize && len(src) >= gcmsivBlockSize && acc(dst)
	//@ invariant forall k int :: 0 <= k && k < len(src) ==> acc(&src[k], 1/4)
	//@ invariant forall k int :: 0 <= k && k < i ==> dst[k] == src[k]
	for i := 0; i < gcmsivBlockSize; {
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
ensures  ok == (len(src) < gcmsivBlockSize)
ensures  ok ==> forall i int :: 0 <= i && i < len(src) ==> dst[i] == src[i]
ensures  ok ==> forall i int :: len(src) <= i && i < gcmsivBlockSize ==> dst[i] == 0
@*/

func gcmsivPadLastBlock(dst *[gcmsivBlockSize]byte, src []byte) (ok bool) {
	rem := len(src)
	if rem >= gcmsivBlockSize {
		return false
	}
	//@ invariant 0 <= i && i <= rem && 0 <= rem && rem == len(src) && rem < gcmsivBlockSize && acc(dst)
	//@ invariant forall k int :: 0 <= k && k < len(src) ==> acc(&src[k], 1/4)
	//@ invariant forall k int :: 0 <= k && k < i ==> dst[k] == src[k]
	for i := 0; i < rem; {
		dst[i] = src[i]
		i++
	}
	//@ invariant rem <= j && j <= gcmsivBlockSize && 0 <= rem && rem == len(src) && rem < gcmsivBlockSize && acc(dst)
	//@ invariant forall k int :: 0 <= k && k < len(src) ==> acc(&src[k], 1/4)
	//@ invariant forall k int :: 0 <= k && k < rem ==> dst[k] == src[k]
	//@ invariant forall k int :: rem <= k && k < j ==> dst[k] == 0
	for j := rem; j < gcmsivBlockSize; {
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
ensures  ok == (0 <= count && count <= gcmsivBlockSize && count <= len(dst))
ensures  ok ==> forall i int :: 0 <= i && i < count ==> dst[i] == src[i]
@*/

func gcmsivWriteBlock(dst []byte, src *[gcmsivBlockSize]byte, count int) (ok bool) {
	if count < 0 || count > gcmsivBlockSize || count > len(dst) {
		return false
	}
	//@ invariant 0 <= i && i <= count && 0 <= count && count <= gcmsivBlockSize && count <= len(dst) && acc(src, 1/4)
	//@ invariant forall k int :: 0 <= k && k < len(dst) ==> acc(&dst[k])
	//@ invariant forall k int :: 0 <= k && k < i ==> dst[k] == src[k]
	for i := 0; i < count; {
		dst[i] = src[i]
		i++
	}
	return true
}

/*@
requires acc(dst)
ensures  acc(dst)
ensures  ok == (0 <= aadLen && aadLen <= maxRFC8452Bytes && 0 <= ptLen && ptLen <= maxRFC8452Bytes)
ensures  ok ==> dst[5] == 0 && dst[6] == 0 && dst[7] == 0 && dst[13] == 0 && dst[14] == 0 && dst[15] == 0
ensures  ok ==> 0 <= dst[4] && dst[4] <= 128 && 0 <= dst[12] && dst[12] <= 128
@*/

func gcmsivEncodeLengthBlock(dst *[gcmsivBlockSize]byte, aadLen, ptLen int64) (ok bool) {
	aadBits, okAAD := gcmsivCheckedByteLen(aadLen)
	ptBits, okPT := gcmsivCheckedByteLen(ptLen)
	if !okAAD || !okPT {
		return false
	}
	a := aadBits
	dst[0] = byte(a % 256)
	a /= 256
	dst[1] = byte(a % 256)
	a /= 256
	dst[2] = byte(a % 256)
	a /= 256
	dst[3] = byte(a % 256)
	a /= 256
	dst[4] = byte(a % 256)
	a /= 256
	dst[5] = byte(a % 256)
	a /= 256
	dst[6] = byte(a % 256)
	a /= 256
	dst[7] = byte(a % 256)

	p := ptBits
	dst[8] = byte(p % 256)
	p /= 256
	dst[9] = byte(p % 256)
	p /= 256
	dst[10] = byte(p % 256)
	p /= 256
	dst[11] = byte(p % 256)
	p /= 256
	dst[12] = byte(p % 256)
	p /= 256
	dst[13] = byte(p % 256)
	p /= 256
	dst[14] = byte(p % 256)
	p /= 256
	dst[15] = byte(p % 256)
	return true
}

/*@
requires acc(inBlk) && acc(nonce, 1/4)
ensures  acc(inBlk) && acc(nonce, 1/4)
ensures  ok == (0 <= ctr && ctr < gcmsivSubKeyBlocks)
ensures  ok ==> inBlk[0] == byte(ctr) && inBlk[1] == 0 && inBlk[2] == 0 && inBlk[3] == 0
ensures  ok ==> forall i int :: 0 <= i && i < NonceSize ==> inBlk[4+i] == nonce[i]
@*/

func gcmsivInitKDFBlock(inBlk *[gcmsivBlockSize]byte, nonce *[NonceSize]byte, ctr int) (ok bool) {
	if ctr < 0 || ctr >= gcmsivSubKeyBlocks {
		return false
	}
	inBlk[0] = byte(ctr)
	inBlk[1] = 0
	inBlk[2] = 0
	inBlk[3] = 0
	//@ invariant 0 <= i && i <= NonceSize && acc(inBlk) && acc(nonce, 1/4)
	//@ invariant inBlk[0] == byte(ctr) && inBlk[1] == 0 && inBlk[2] == 0 && inBlk[3] == 0
	//@ invariant forall k int :: 0 <= k && k < i ==> inBlk[4+k] == nonce[k]
	for i := 0; i < NonceSize; {
		inBlk[4+i] = nonce[i]
		i++
	}
	return true
}

/*@
requires acc(raw) && acc(outBlk, 1/4)
ensures  acc(raw) && acc(outBlk, 1/4)
ensures  ok == (0 <= ctr && ctr < gcmsivSubKeyBlocks)
ensures  ok ==> forall i int :: 0 <= i && i < 8 ==> raw[ctr*8+i] == outBlk[i]
@*/

func gcmsivCopyKDFHalf(raw *[gcmsivSubKeyBytes]byte, outBlk *[gcmsivBlockSize]byte, ctr int) (ok bool) {
	if ctr < 0 || ctr >= gcmsivSubKeyBlocks {
		return false
	}
	base := ctr * 8
	//@ invariant 0 <= i && i <= 8 && 0 <= ctr && ctr < gcmsivSubKeyBlocks && base == ctr*8 && acc(raw) && acc(outBlk, 1/4)
	//@ invariant forall k int :: 0 <= k && k < i ==> raw[base+k] == outBlk[k]
	for i := 0; i < 8; {
		raw[base+i] = outBlk[i]
		i++
	}
	return true
}

/*@
requires acc(raw, 1/4) && acc(authKey) && acc(encKey)
ensures  acc(raw, 1/4) && acc(authKey) && acc(encKey)
ensures  forall i int :: 0 <= i && i < 16 ==> authKey[i] == raw[i]
ensures  forall i int :: 0 <= i && i < 32 ==> encKey[i] == raw[16+i]
@*/

func gcmsivSplitDerivedKeys(raw *[gcmsivSubKeyBytes]byte, authKey *[16]byte, encKey *[32]byte) {
	//@ invariant 0 <= i && i <= 16 && acc(raw, 1/4) && acc(authKey) && acc(encKey)
	//@ invariant forall k int :: 0 <= k && k < i ==> authKey[k] == raw[k]
	for i := 0; i < 16; {
		authKey[i] = raw[i]
		i++
	}
	//@ invariant 0 <= j && j <= 32 && acc(raw, 1/4) && acc(authKey) && acc(encKey)
	//@ invariant forall k int :: 0 <= k && k < 16 ==> authKey[k] == raw[k]
	//@ invariant forall k int :: 0 <= k && k < j ==> encKey[k] == raw[16+k]
	for j := 0; j < 32; {
		encKey[j] = raw[16+j]
		j++
	}
}

/*@
requires acc(s) && acc(polyvalOut, 1/4) && acc(nonce, 1/4)
requires forall i int :: 0 <= i && i < gcmsivBlockSize ==> 0 <= polyvalOut[i] && polyvalOut[i] <= 255
ensures  acc(s) && acc(polyvalOut, 1/4) && acc(nonce, 1/4)
ensures  forall i int :: 0 <= i && i < gcmsivBlockSize ==> 0 <= polyvalOut[i] && polyvalOut[i] <= 255
ensures  s[12] == polyvalOut[12] && s[13] == polyvalOut[13] && s[14] == polyvalOut[14]
ensures  0 <= s[15] && s[15] < 128
@*/

func gcmsivMaskTagPreimage(s, polyvalOut *[gcmsivBlockSize]byte, nonce *[NonceSize]byte) {
	//@ invariant 0 <= i && i <= NonceSize && acc(s) && acc(polyvalOut, 1/4) && acc(nonce, 1/4)
	//@ invariant forall k int :: 0 <= k && k < gcmsivBlockSize ==> 0 <= polyvalOut[k] && polyvalOut[k] <= 255
	for i := 0; i < NonceSize; {
		s[i] = polyvalOut[i] ^ nonce[i]
		i++
	}
	s[12] = polyvalOut[12]
	s[13] = polyvalOut[13]
	s[14] = polyvalOut[14]
	v15 := int(polyvalOut[15])
	s[15] = byte(v15 % 128) //nolint:gosec // in [0, 127]
}

/*@
requires acc(ctr) && acc(tag, 1/4)
requires forall i int :: 0 <= i && i < TagSize ==> 0 <= tag[i] && tag[i] <= 255
ensures  acc(ctr) && acc(tag, 1/4)
ensures  forall i int :: 0 <= i && i < TagSize ==> 0 <= tag[i] && tag[i] <= 255
ensures  forall i int :: 0 <= i && i < TagSize ==> 0 <= ctr[i] && ctr[i] <= 255
ensures  forall i int :: 0 <= i && i < 15 ==> ctr[i] == tag[i]
ensures  128 <= ctr[15] && ctr[15] <= 255
@*/

func gcmsivInitCounterBlock(ctr *[gcmsivBlockSize]byte, tag *[TagSize]byte) {
	//@ invariant 0 <= i && i <= 15 && acc(ctr) && acc(tag, 1/4)
	//@ invariant forall k int :: 0 <= k && k < TagSize ==> 0 <= tag[k] && tag[k] <= 255
	//@ invariant forall k int :: 0 <= k && k < i ==> ctr[k] == tag[k] && 0 <= ctr[k] && ctr[k] <= 255
	for i := 0; i < 15; {
		ctr[i] = tag[i]
		i++
	}
	v15 := int(tag[15])
	ctr[15] = byte(128 + (v15 % 128))
}

/*@
requires acc(ctr)
requires forall i int :: 0 <= i && i < gcmsivBlockSize ==> 0 <= ctr[i] && ctr[i] <= 255
ensures  acc(ctr)
ensures  forall i int :: 0 <= i && i < gcmsivBlockSize ==> 0 <= ctr[i] && ctr[i] <= 255
ensures  forall i int :: 4 <= i && i < gcmsivBlockSize ==> ctr[i] == old(ctr[i])
ensures  old(ctr[15]) >= 128 ==> ctr[15] >= 128
@*/

func gcmsivIncCounterLE32(ctr *[gcmsivBlockSize]byte) {
	carry := 1
	//@ invariant 0 <= i && i <= 4 && acc(ctr) && (carry == 0 || carry == 1)
	//@ invariant forall k int :: 0 <= k && k < gcmsivBlockSize ==> 0 <= ctr[k] && ctr[k] <= 255
	//@ invariant forall k int :: 4 <= k && k < gcmsivBlockSize ==> ctr[k] == old(ctr[k])
	for i := 0; i < 4; {
		sum := int(ctr[i]) + carry
		ctr[i] = byte(sum % 256) //nolint:gosec // in [0, 255]
		carry = sum / 256
		i++
	}
}

/*@
requires acc(dst)
requires forall k int :: 0 <= k && k < len(tagSlice) ==> acc(&tagSlice[k], 1/4)
ensures  acc(dst)
ensures  forall k int :: 0 <= k && k < len(tagSlice) ==> acc(&tagSlice[k], 1/4)
ensures  ok == (len(tagSlice) == TagSize)
ensures  ok ==> forall i int :: 0 <= i && i < TagSize ==> dst[i] == tagSlice[i]
@*/

func gcmsivExtractTag16(dst *[TagSize]byte, tagSlice []byte) (ok bool) {
	if len(tagSlice) != TagSize {
		return false
	}
	//@ invariant 0 <= i && i <= TagSize && len(tagSlice) == TagSize && acc(dst)
	//@ invariant forall k int :: 0 <= k && k < len(tagSlice) ==> acc(&tagSlice[k], 1/4)
	//@ invariant forall k int :: 0 <= k && k < i ==> dst[k] == tagSlice[k]
	for i := 0; i < TagSize; {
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

func gcmsivOpenTagDecision(tagEq uint8) (accept, zeroizePT bool) {
	if tagEq != 1 {
		return false, true
	}
	return true, false
}
