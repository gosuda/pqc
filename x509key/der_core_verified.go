package x509key

// Layer 1 Gobra-subset pure core for strict canonical X.509 ASN.1 DER TLV parsing
// and minimal-length encoding across SubjectPublicKeyInfo (SPKI) and PKCS#8 v0/v1
// envelopes, OID/BIT STRING/OCTET STRING/INTEGER validation, and RFC 9881/9935
// CHOICE structures without panics or non-canonical length encodings.
// Free of imports, locks, syscalls, clear(), range loops, and heap allocations.

const (
	derCoreTagInteger     byte = 0x02
	derCoreTagBitString   byte = 0x03
	derCoreTagOctetString byte = 0x04
	derCoreTagOID         byte = 0x06
	derCoreTagSequence    byte = 0x30
	derCoreTagImplicit0   byte = 0x80
	derCoreTagImplicit1   byte = 0x81
	derCoreTagAttributes  byte = 0xA0

	derCoreMaxLen          = 2147483647
	derCoreMaxBeforeMul256 = 8388607
)

// derTLVSpan locates one canonical DER TLV value slice [ValStart, ValEnd) within a buffer.
type derTLVSpan struct {
	Tag        byte
	ValStart   int
	ValEnd     int
	NextOffset int
}

// derSPKISpans holds verified byte spans for a canonical DER SubjectPublicKeyInfo envelope.
type derSPKISpans struct {
	AlgStart int
	AlgEnd   int
	PubStart int
	PubEnd   int
}

// derPKCS8Spans holds verified byte spans for a canonical DER PKCS#8 v0/v1 envelope.
type derPKCS8Spans struct {
	Version  int
	AlgStart int
	AlgEnd   int
	PKStart  int
	PKEnd    int
	HasPub   bool
	PubStart int
	PubEnd   int
}

/*@
pure
decreases
@*/

func validDERVersionCore(ver int) bool {
	return ver == 0 || ver == 1
}

/*@
pure
decreases
@*/

func validDERSliceBoundsCore(off int, end int, total int) bool {
	return 0 <= off && off <= end && end <= total
}

/*@
pure
decreases
@*/

func validDEROptionalV1TagCore(ver int, tag byte) bool {
	return ver == 1 && tag == derCoreTagImplicit1
}

/*@
pure
decreases
@*/

func validDERLongHeaderCore(lenStart int, numBytes int, end int, total int) bool {
	return validDERSliceBoundsCore(lenStart, end, total) && 1 <= numBytes && numBytes <= 4 && end-lenStart >= numBytes
}

/*@
pure
decreases
@*/

func validDERByteValCore(v int) bool {
	return 0 <= v && v < 256
}

/*@
pure
decreases
@*/

func validDERLongValCore(val int, avail int) bool {
	return 128 <= val && val <= avail
}

/*@
requires forall k int :: 0 <= k && k < len(src) ==> acc(&src[k], 1/8)
ensures  forall k int :: 0 <= k && k < len(src) ==> acc(&src[k], 1/8)
ensures  forall k int :: 0 <= k && k < len(src) ==> src[k] == old(src[k])
ensures  ok ==> (validDERLongHeaderCore(lenStart, numBytes, end, len(src)) && src[lenStart] != 0 && 128 <= valLen && valLen <= end - (lenStart + numBytes))
ensures  !ok ==> valLen == 0
@*/

func parseDERLongLengthAtCore(src []byte, lenStart int, numBytes int, end int) (valLen int, ok bool) {
	if !validDERLongHeaderCore(lenStart, numBytes, end, len(src)) || src[lenStart] == 0 {
		return 0, false
	}
	total := 0
	//@ invariant 0 <= i && i <= numBytes && 0 <= total && total <= derCoreMaxLen
	//@ invariant forall k int :: 0 <= k && k < len(src) ==> acc(&src[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < len(src) ==> src[k] == old(src[k])
	//@ invariant src[lenStart] != 0
	for i := 0; i < numBytes; {
		if total > derCoreMaxBeforeMul256 {
			return 0, false
		}
		cur := int(src[lenStart+i])
		if !validDERByteValCore(cur) {
			return 0, false
		}
		total = total*256 + cur
		i++
	}
	if !validDERLongValCore(total, end-(lenStart+numBytes)) {
		return 0, false
	}
	return total, true
}

/*@
requires forall k int :: 0 <= k && k < len(src) ==> acc(&src[k], 1/8)
ensures  forall k int :: 0 <= k && k < len(src) ==> acc(&src[k], 1/8)
ensures  ok ==> (0 <= off && off + 2 <= span.ValStart && span.ValStart <= off + 6 && span.ValStart <= span.ValEnd && span.ValEnd == span.NextOffset && span.NextOffset <= end && end <= len(src))
ensures  ok ==> (span.Tag == src[off] && src[off+1] != 0x80)
ensures  (ok && int(src[off+1]) < 128) ==> (span.ValStart == off + 2 && span.ValEnd - span.ValStart == int(src[off+1]))
ensures  (ok && int(src[off+1]) >= 128) ==> (1 <= int(src[off+1])-128 && int(src[off+1])-128 <= 4 && span.ValStart == off + 2 + int(src[off+1]) - 128 && off + 2 < span.ValStart && src[off+2] != 0 && span.ValEnd - span.ValStart >= 128)
ensures  !ok ==> (span.ValStart == 0 && span.ValEnd == 0 && span.NextOffset == 0)
@*/

func parseDERHeaderAtCore(src []byte, off int, end int) (span derTLVSpan, ok bool) {
	if !validDERSliceBoundsCore(off, end, len(src)) || end-off < 2 {
		return derTLVSpan{}, false
	}
	tag := src[off]
	if src[off+1] == 0x80 {
		return derTLVSpan{}, false
	}
	b1 := int(src[off+1])
	if b1 < 0 || b1 >= 256 {
		return derTLVSpan{}, false
	}
	if b1 < 128 {
		valStart := off + 2
		if end-valStart < b1 {
			return derTLVSpan{}, false
		}
		return derTLVSpan{Tag: tag, ValStart: valStart, ValEnd: valStart + b1, NextOffset: valStart + b1}, true
	}
	numBytes := b1 - 128
	valLen, lenOK := parseDERLongLengthAtCore(src, off+2, numBytes, end)
	if !lenOK {
		return derTLVSpan{}, false
	}
	valStart := off + 2 + numBytes
	return derTLVSpan{Tag: tag, ValStart: valStart, ValEnd: valStart + valLen, NextOffset: valStart + valLen}, true
}

/*@
requires forall k int :: 0 <= k && k < len(src) ==> acc(&src[k], 1/8)
ensures  forall k int :: 0 <= k && k < len(src) ==> acc(&src[k], 1/8)
ensures  ok ==> (2 <= span.ValStart && span.ValStart <= 6 && span.ValStart <= span.ValEnd && span.ValEnd == span.NextOffset && span.NextOffset <= len(src))
ensures  !ok ==> (span.ValStart == 0 && span.ValEnd == 0 && span.NextOffset == 0)
@*/

func parseDERHeaderSpanCore(src []byte) (span derTLVSpan, ok bool) {
	return parseDERHeaderAtCore(src, 0, len(src))
}

/*@
requires forall k int :: 0 <= k && k < len(src) ==> acc(&src[k], 1/8)
ensures  forall k int :: 0 <= k && k < len(src) ==> acc(&src[k], 1/8)
ensures  ok ==> (2 <= valStart && valStart <= 6 && valStart <= valEnd && valEnd == len(src) && src[0] == exactTag)
ensures  !ok ==> (valStart == 0 && valEnd == 0)
@*/

func parseDERExactTLVCore(src []byte, exactTag byte) (valStart int, valEnd int, ok bool) {
	span, valid := parseDERHeaderAtCore(src, 0, len(src))
	if !valid || span.Tag != exactTag || span.NextOffset != len(src) {
		return 0, 0, false
	}
	return span.ValStart, span.ValEnd, true
}

/*@
requires forall k int :: 0 <= k && k < len(src) ==> acc(&src[k], 1/8)
ensures  forall k int :: 0 <= k && k < len(src) ==> acc(&src[k], 1/8)
ensures  ok ==> (0 <= val && val < 128 && 0 <= off && off + 3 <= nextOff && nextOff <= end && end <= len(src))
ensures  !ok ==> (val == 0 && nextOff == 0)
@*/

func parseDERSmallNonNegIntAtCore(src []byte, off int, end int) (val int, nextOff int, ok bool) {
	span, valid := parseDERHeaderAtCore(src, off, end)
	if !valid || span.Tag != derCoreTagInteger || span.ValEnd-span.ValStart != 1 {
		return 0, 0, false
	}
	v := int(src[span.ValStart])
	if v < 0 || v >= 128 {
		return 0, 0, false
	}
	return v, span.NextOffset, true
}

/*@
requires forall k int :: 0 <= k && k < len(src) ==> acc(&src[k], 1/8)
ensures  forall k int :: 0 <= k && k < len(src) ==> acc(&src[k], 1/8)
ensures  ok ==> (0 <= off && off + 2 < end && end <= len(src) && src[off] == derCoreTagOID)
@*/

func parseDEROIDOnlyAtCore(src []byte, off int, end int) (ok bool) {
	span, valid := parseDERHeaderAtCore(src, off, end)
	if !valid || span.Tag != derCoreTagOID || span.NextOffset != end || span.ValEnd <= span.ValStart {
		return false
	}
	return true
}

/*@
requires forall k int :: 0 <= k && k < len(src) ==> acc(&src[k], 1/8)
ensures  forall k int :: 0 <= k && k < len(src) ==> acc(&src[k], 1/8)
ensures  ok ==> (0 <= off && off + 3 <= dataStart && dataStart <= dataEnd && dataEnd == end && end <= len(src) && src[dataStart-1] == 0)
ensures  !ok ==> (dataStart == 0 && dataEnd == 0)
@*/

func parseDERBitStringZeroUnusedAtCore(src []byte, off int, end int) (dataStart int, dataEnd int, ok bool) {
	span, valid := parseDERHeaderAtCore(src, off, end)
	if !valid || span.Tag != derCoreTagBitString || span.NextOffset != end || span.ValEnd-span.ValStart < 1 {
		return 0, 0, false
	}
	if src[span.ValStart] != 0 {
		return 0, 0, false
	}
	return span.ValStart + 1, span.ValEnd, true
}

/*@
requires forall k int :: 0 <= k && k < len(src) ==> acc(&src[k], 1/8)
ensures  forall k int :: 0 <= k && k < len(src) ==> acc(&src[k], 1/8)
ensures  ok ==> validDERVersionCore(ver)
ensures  (ok && !hasPub) ==> (validDERSliceBoundsCore(off, end, len(src)) && off == end && dataStart == 0 && dataEnd == 0)
ensures  (ok && hasPub) ==> (ver == 1 && 0 <= off && off + 3 <= dataStart && dataStart <= dataEnd && dataEnd == end && end <= len(src) && src[dataStart-1] == 0)
ensures  !ok ==> (!hasPub && dataStart == 0 && dataEnd == 0)
@*/

func parseDEROptionalV1PubKeyAtCore(ver int, src []byte, off int, end int) (hasPub bool, dataStart int, dataEnd int, ok bool) {
	if !validDERVersionCore(ver) || !validDERSliceBoundsCore(off, end, len(src)) {
		return false, 0, 0, false
	}
	if off == end {
		return false, 0, 0, true
	}
	span, valid := parseDERHeaderAtCore(src, off, end)
	if !valid || span.NextOffset != end || !validDEROptionalV1TagCore(ver, span.Tag) {
		return false, 0, 0, false
	}
	if span.ValEnd-span.ValStart < 1 || src[span.ValStart] != 0 {
		return false, 0, 0, false
	}
	return true, span.ValStart + 1, span.ValEnd, true
}

/*@
requires forall k int :: 0 <= k && k < len(der) ==> acc(&der[k], 1/8)
ensures  forall k int :: 0 <= k && k < len(der) ==> acc(&der[k], 1/8)
ensures  ok ==> (0 < sp.AlgStart && sp.AlgStart < sp.AlgEnd && sp.AlgEnd < sp.PubStart && sp.PubStart <= sp.PubEnd && sp.PubEnd == len(der))
ensures  !ok ==> (sp.AlgStart == 0 && sp.AlgEnd == 0 && sp.PubStart == 0 && sp.PubEnd == 0)
@*/

func parseDERSPKISpansCore(der []byte) (sp derSPKISpans, ok bool) {
	seqStart, seqEnd, seqOK := parseDERExactTLVCore(der, derCoreTagSequence)
	if !seqOK {
		return derSPKISpans{}, false
	}
	algSpan, algOK := parseDERHeaderAtCore(der, seqStart, seqEnd)
	if !algOK || algSpan.Tag != derCoreTagSequence || !parseDEROIDOnlyAtCore(der, algSpan.ValStart, algSpan.ValEnd) {
		return derSPKISpans{}, false
	}
	pubStart, pubEnd, pubOK := parseDERBitStringZeroUnusedAtCore(der, algSpan.NextOffset, seqEnd)
	if !pubOK {
		return derSPKISpans{}, false
	}
	return derSPKISpans{
		AlgStart: algSpan.ValStart,
		AlgEnd:   algSpan.ValEnd,
		PubStart: pubStart,
		PubEnd:   pubEnd,
	}, true
}

/*@
requires forall k int :: 0 <= k && k < len(der) ==> acc(&der[k], 1/8)
ensures  forall k int :: 0 <= k && k < len(der) ==> acc(&der[k], 1/8)
ensures  ok ==> (validDERVersionCore(ver) && 0 < algStart && algStart < algEnd && algEnd == afterAlg && afterAlg <= seqEnd && seqEnd <= len(der))
ensures  !ok ==> (ver == 0 && algStart == 0 && algEnd == 0 && afterAlg == 0)
@*/

func parseDERPKCS8PrefixCore(der []byte, seqStart int, seqEnd int) (ver int, algStart int, algEnd int, afterAlg int, ok bool) {
	v, afterVer, verOK := parseDERSmallNonNegIntAtCore(der, seqStart, seqEnd)
	if !verOK || !validDERVersionCore(v) {
		return 0, 0, 0, 0, false
	}
	algSpan, algOK := parseDERHeaderAtCore(der, afterVer, seqEnd)
	if !algOK || algSpan.Tag != derCoreTagSequence || !parseDEROIDOnlyAtCore(der, algSpan.ValStart, algSpan.ValEnd) {
		return 0, 0, 0, 0, false
	}
	return v, algSpan.ValStart, algSpan.ValEnd, algSpan.NextOffset, true
}

/*@
requires forall k int :: 0 <= k && k < len(der) ==> acc(&der[k], 1/8)
ensures  forall k int :: 0 <= k && k < len(der) ==> acc(&der[k], 1/8)
ensures  ok ==> validDERVersionCore(sp.Version)
ensures  ok ==> (0 < sp.AlgStart && sp.AlgStart < sp.AlgEnd && sp.AlgEnd < sp.PKStart && sp.PKStart <= sp.PKEnd && sp.PKEnd <= len(der))
ensures  (ok && sp.HasPub) ==> (sp.Version == 1 && sp.PKEnd < sp.PubStart && sp.PubStart <= sp.PubEnd && sp.PubEnd == len(der))
ensures  (ok && !sp.HasPub) ==> (sp.PKEnd == len(der) && sp.PubStart == 0 && sp.PubEnd == 0)
ensures  !ok ==> (sp.AlgStart == 0 && sp.PKStart == 0 && !sp.HasPub)
@*/

func parseDERPKCS8SpansCore(der []byte) (sp derPKCS8Spans, ok bool) {
	seqStart, seqEnd, seqOK := parseDERExactTLVCore(der, derCoreTagSequence)
	if !seqOK {
		return derPKCS8Spans{}, false
	}
	ver, algStart, algEnd, afterAlg, preOK := parseDERPKCS8PrefixCore(der, seqStart, seqEnd)
	if !preOK {
		return derPKCS8Spans{}, false
	}
	pkSpan, pkOK := parseDERHeaderAtCore(der, afterAlg, seqEnd)
	if !pkOK || pkSpan.Tag != derCoreTagOctetString {
		return derPKCS8Spans{}, false
	}
	hasPub, pubStart, pubEnd, pubOK := parseDEROptionalV1PubKeyAtCore(ver, der, pkSpan.NextOffset, seqEnd)
	if !pubOK {
		return derPKCS8Spans{}, false
	}
	return derPKCS8Spans{
		Version:  ver,
		AlgStart: algStart,
		AlgEnd:   algEnd,
		PKStart:  pkSpan.ValStart,
		PKEnd:    pkSpan.ValEnd,
		HasPub:   hasPub,
		PubStart: pubStart,
		PubEnd:   pubEnd,
	}, true
}

/*@
requires forall k int :: 0 <= k && k < len(seqBody) ==> acc(&seqBody[k], 1/8)
ensures  forall k int :: 0 <= k && k < len(seqBody) ==> acc(&seqBody[k], 1/8)
ensures  ok ==> (2 <= seedStart && seedStart <= seedEnd && seedEnd + 2 <= expStart && expStart <= expEnd && expEnd == len(seqBody))
ensures  !ok ==> (seedStart == 0 && seedEnd == 0 && expStart == 0 && expEnd == 0)
@*/

func parseDERBothChoiceSpansCore(seqBody []byte) (seedStart int, seedEnd int, expStart int, expEnd int, ok bool) {
	s1, ok1 := parseDERHeaderAtCore(seqBody, 0, len(seqBody))
	if !ok1 || s1.Tag != derCoreTagOctetString {
		return 0, 0, 0, 0, false
	}
	s2, ok2 := parseDERHeaderAtCore(seqBody, s1.NextOffset, len(seqBody))
	if !ok2 || s2.Tag != derCoreTagOctetString || s2.NextOffset != len(seqBody) {
		return 0, 0, 0, 0, false
	}
	return s1.ValStart, s1.ValEnd, s2.ValStart, s2.ValEnd, true
}

/*@
requires acc(dst)
ensures  acc(dst)
ensures  ok == (0 <= n && n <= derCoreMaxLen)
ensures  ok ==> (1 <= written && written <= 5)
ensures  (ok && n < 128) ==> (written == 1 && int(dst[0]) == n)
ensures  (ok && 128 <= n && n < 256) ==> (written == 2 && dst[0] == 0x81 && dst[1] != 0 && int(dst[1]) == n)
ensures  (ok && 256 <= n && n < 65536) ==> (written == 3 && dst[0] == 0x82 && dst[1] != 0)
ensures  (ok && 65536 <= n && n < 16777216) ==> (written == 4 && dst[0] == 0x83 && dst[1] != 0)
ensures  (ok && 16777216 <= n && n <= derCoreMaxLen) ==> (written == 5 && dst[0] == 0x84 && dst[1] != 0)
ensures  !ok ==> written == 0
@*/

func encodeDERLengthCore(dst *[5]byte, n int) (written int, ok bool) {
	if n < 0 || n > derCoreMaxLen {
		return 0, false
	}
	if n < 128 {
		dst[0] = byte(n)
		return 1, true
	}
	if n < 256 {
		dst[0] = 0x81
		dst[1] = byte(n)
		return 2, true
	}
	if n < 65536 {
		hi := n / 256
		lo := n - hi*256
		dst[0] = 0x82
		dst[1] = byte(hi)
		dst[2] = byte(lo) //nolint:gosec // bounded in [0, 255]
		return 3, true
	}
	if n < 16777216 {
		b2 := n / 65536
		rem := n - b2*65536
		b1 := rem / 256
		b0 := rem - b1*256
		dst[0] = 0x83
		dst[1] = byte(b2)
		dst[2] = byte(b1) //nolint:gosec // bounded in [0, 255]
		dst[3] = byte(b0) //nolint:gosec // bounded in [0, 255]
		return 4, true
	}
	b3 := n / 16777216
	rem3 := n - b3*16777216
	b2 := rem3 / 65536
	rem2 := rem3 - b2*65536
	b1 := rem2 / 256
	b0 := rem2 - b1*256
	dst[0] = 0x84
	dst[1] = byte(b3)
	dst[2] = byte(b2) //nolint:gosec // bounded in [0, 255]
	dst[3] = byte(b1) //nolint:gosec // bounded in [0, 255]
	dst[4] = byte(b0) //nolint:gosec // bounded in [0, 255]
	return 5, true
}

/*@
requires acc(dst)
ensures  acc(dst)
ensures  ok == (0 <= bodyLen && bodyLen <= derCoreMaxLen - 6)
ensures  ok ==> (2 <= hdrLen && hdrLen <= 6 && totalLen == hdrLen + bodyLen && dst[0] == tag)
ensures  !ok ==> (hdrLen == 0 && totalLen == 0)
@*/

func encodeDERTLVHeaderCore(dst *[6]byte, tag byte, bodyLen int) (hdrLen int, totalLen int, ok bool) {
	if bodyLen < 0 || bodyLen > derCoreMaxLen-6 {
		return 0, 0, false
	}
	var lenBuf /*@ @ @*/ [5]byte
	nLen, lenOK := encodeDERLengthCore(&lenBuf, bodyLen)
	if !lenOK {
		return 0, 0, false
	}
	dst[0] = tag
	//@ invariant 0 <= i && i <= nLen && acc(dst) && acc(&lenBuf)
	//@ invariant dst[0] == tag
	//@ invariant forall k int :: 0 <= k && k < i ==> dst[1+k] == lenBuf[k]
	for i := 0; i < nLen; {
		dst[1+i] = lenBuf[i]
		i++
	}
	return 1 + nLen, 1 + nLen + bodyLen, true
}
