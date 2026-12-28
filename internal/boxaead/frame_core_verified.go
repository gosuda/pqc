package boxaead

// Layer 1 Gobra-subset pure core for all 4 v2 BoxAEAD suites: per-suite nonce/tag/limit
// layout, CTX tag split bounds, STREAM frame header encode/decode, STREAM nonce and
// AAD header construction, and overflow-free epoch/sequence/byte-ceiling/final-flag state machine.
// Free of imports, locks, syscalls, clear(), range loops, and heap allocations.

const (
	coreAEADAEGIS256CMT        uint16 = 0x0001
	coreAEADXChaCha20CTX       uint16 = 0x0002
	coreAEADAES256GCMSIVDetCTX uint16 = 0x0005
	coreAEADXAES256GCMCTX      uint16 = 0x0006

	coreSymKeySize         = 32
	coreOrigTagSize        = 16
	coreCTXTagSize         = 32
	coreFrameHeaderSize    = 5
	coreMaxNoncePrefix     = 23
	coreFrameAADHeaderLen  = 21
	coreMaxInt32           = 2147483647
	coreMaxStreamPayload32 = uint32(2147483610)
	coreMaxStreamPayload48 = uint32(2147483594)

	coreFrameData     uint8 = 0x00
	coreFrameFinal    uint8 = 0x01
	coreFrameRekey    uint8 = 0x02
	coreFrameDelegate uint8 = 0x03

	coreMaxAEGISPlaintext    uint64 = 2305843009213693951
	coreMaxChaChaPlaintext   uint64 = 274877906880
	coreMaxAESGCMPlaintext   uint64 = 68719476704
	coreMaxAESGCMAAD         uint64 = 2305843009213693951
	coreMaxRFC8452Bytes      uint64 = 68719476736
	coreNoAADLimit           uint64 = 18446744073709551615
	coreAESGCMAutoRekey      uint64 = 8388608
	coreAESGCMAutoRekeyBytes uint64 = 17179869184
	coreMaxUint64            uint64 = 18446744073709551615
)

// boxAEADSuiteSpec captures verified wire sizes, nonce derivation geometry, and byte ceilings
// for one of the 4 registered v2 BoxAEAD suites.
type boxAEADSuiteSpec struct {
	AEADID         uint16
	NonceSize      int
	TagSize        int
	NoncePrefixLen int
	AutoRekeyAt    uint64
	AutoRekeyBytes uint64
	MaxPlaintext   uint64
	MaxAAD         uint64
	StreamAllowed  bool
	UsesCTX        bool
}

// streamCoreState captures the verified STREAM framing state machine across epochs,
// frame sequences, per-epoch byte budgets, rekey transitions, and terminal final-frame closure.
type streamCoreState struct {
	AEADID          uint16
	NoncePrefixLen  int
	TagSize         int
	AutoRekeyAt     uint64
	AutoRekeyBytes  uint64
	MaxFramePayload uint32
	Epoch           uint64
	Seq             uint64
	EpochBytes      uint64
	LastWasRekey    bool
	FinalSeen       bool
	Closed          bool
}

// streamFrameHeader holds the decoded 5-byte STREAM frame header (PlaintextLen || FrameType).
type streamFrameHeader struct {
	PlaintextLen uint32
	FrameType    uint8
}

// streamNonceParams groups scalar inputs for STREAM nonce derivation.
type streamNonceParams struct {
	PrefixLen int
	Seq       uint64
	FrameType uint8
}

// streamAADParams groups scalar inputs for STREAM 21-byte frame AAD header encoding.
type streamAADParams struct {
	Epoch     uint64
	Seq       uint64
	FrameType uint8
	PTLen     uint32
}

/*@
pure
decreases
@*/

func validBoxAEADIDCore(aeadID uint16) bool {
	return aeadID == coreAEADAEGIS256CMT ||
		aeadID == coreAEADXChaCha20CTX ||
		aeadID == coreAEADAES256GCMSIVDetCTX ||
		aeadID == coreAEADXAES256GCMCTX
}

/*@
pure
decreases
@*/

func validStreamFrameTypeCore(frameType uint8) bool {
	return frameType == coreFrameData ||
		frameType == coreFrameFinal ||
		frameType == coreFrameRekey ||
		frameType == coreFrameDelegate
}

/*@
pure
decreases
@*/

func needsAutoRekeyCore(st streamCoreState) bool {
	return (st.AutoRekeyAt != 0 && st.Seq >= st.AutoRekeyAt) ||
		(st.AutoRekeyBytes != 0 && st.EpochBytes >= st.AutoRekeyBytes)
}

/*@
pure
decreases
@*/

func validStreamCoreState(st streamCoreState) bool {
	return (st.NoncePrefixLen == 15 || st.NoncePrefixLen == 23) &&
		((st.TagSize == 32 && st.MaxFramePayload <= coreMaxStreamPayload32) ||
			(st.TagSize == 48 && st.MaxFramePayload <= coreMaxStreamPayload48)) &&
		(!st.FinalSeen || st.Closed)
}

/*@
pure
decreases
@*/

func streamActiveCore(st streamCoreState) bool {
	return validStreamCoreState(st) && !st.Closed && !st.FinalSeen
}

/*@
pure
decreases
@*/

func streamCountersCanAdvanceCore(st streamCoreState, frameType uint8) bool {
	return !(frameType == coreFrameRekey && (st.LastWasRekey || st.Epoch >= coreMaxUint64)) &&
		!((frameType == coreFrameData || frameType == coreFrameDelegate) && st.Seq >= coreMaxUint64)
}

/*@
requires true
ensures  ok == (aeadID == coreAEADXAES256GCMCTX || aeadID == coreAEADAES256GCMSIVDetCTX)
ensures  ok ==> (spec.AEADID == aeadID && (spec.NonceSize == 12 || spec.NonceSize == 24) && spec.TagSize == coreOrigTagSize + coreCTXTagSize && spec.UsesCTX)
ensures  (ok && spec.StreamAllowed) ==> (spec.NoncePrefixLen == 15 && spec.NoncePrefixLen + 9 == spec.NonceSize && spec.AutoRekeyAt == coreAESGCMAutoRekey && spec.AutoRekeyBytes == coreAESGCMAutoRekeyBytes)
ensures  !ok ==> (spec.NonceSize == 0 && spec.TagSize == 0 && !spec.StreamAllowed && !spec.UsesCTX && spec.AutoRekeyAt == 0 && spec.AutoRekeyBytes == 0)
@*/

func lookupAESCTXSuiteCore(aeadID uint16) (spec boxAEADSuiteSpec, ok bool) {
	if aeadID == coreAEADXAES256GCMCTX {
		return boxAEADSuiteSpec{
			AEADID: aeadID, NonceSize: 24, TagSize: coreOrigTagSize + coreCTXTagSize,
			NoncePrefixLen: 15, AutoRekeyAt: coreAESGCMAutoRekey, AutoRekeyBytes: coreAESGCMAutoRekeyBytes,
			MaxPlaintext: coreMaxAESGCMPlaintext, MaxAAD: coreMaxAESGCMAAD,
			StreamAllowed: true, UsesCTX: true,
		}, true
	}
	if aeadID == coreAEADAES256GCMSIVDetCTX {
		return boxAEADSuiteSpec{
			AEADID: aeadID, NonceSize: 12, TagSize: coreOrigTagSize + coreCTXTagSize,
			NoncePrefixLen: 0, AutoRekeyAt: 0, AutoRekeyBytes: 0,
			MaxPlaintext: coreMaxRFC8452Bytes, MaxAAD: coreMaxRFC8452Bytes,
			StreamAllowed: false, UsesCTX: true,
		}, true
	}
	return boxAEADSuiteSpec{}, false
}

/*@
requires true
ensures  ok == validBoxAEADIDCore(aeadID)
ensures  ok ==> spec.AEADID == aeadID
ensures  ok ==> (spec.NonceSize == 12 || spec.NonceSize == 24 || spec.NonceSize == 32)
ensures  ok ==> (spec.TagSize == 32 || spec.TagSize == 48)
ensures  (ok && spec.UsesCTX) ==> spec.TagSize == coreOrigTagSize + coreCTXTagSize
ensures  (ok && spec.StreamAllowed) ==> (spec.NoncePrefixLen + 9 == spec.NonceSize && (spec.NoncePrefixLen == 15 || spec.NoncePrefixLen == 23))
ensures  !ok ==> (spec.NonceSize == 0 && spec.TagSize == 0 && !spec.StreamAllowed && !spec.UsesCTX)
@*/

func lookupBoxAEADSuiteCore(aeadID uint16) (spec boxAEADSuiteSpec, ok bool) {
	if aeadID == coreAEADAEGIS256CMT {
		return boxAEADSuiteSpec{
			AEADID: aeadID, NonceSize: 32, TagSize: 32,
			NoncePrefixLen: 23, AutoRekeyAt: 0, AutoRekeyBytes: 0,
			MaxPlaintext: coreMaxAEGISPlaintext, MaxAAD: coreNoAADLimit,
			StreamAllowed: true, UsesCTX: false,
		}, true
	}
	if aeadID == coreAEADXChaCha20CTX {
		return boxAEADSuiteSpec{
			AEADID: aeadID, NonceSize: 24, TagSize: coreOrigTagSize + coreCTXTagSize,
			NoncePrefixLen: 15, AutoRekeyAt: 0, AutoRekeyBytes: 0,
			MaxPlaintext: coreMaxChaChaPlaintext, MaxAAD: coreNoAADLimit,
			StreamAllowed: true, UsesCTX: true,
		}, true
	}
	return lookupAESCTXSuiteCore(aeadID)
}

/*@
requires 0 <= ptLen && 0 <= aadLen
ensures  supported == validBoxAEADIDCore(aeadID)
ensures  !supported ==> !withinLimits
@*/

func checkAEADLimitsCore(aeadID uint16, ptLen uint64, aadLen uint64) (supported bool, withinLimits bool) {
	spec, ok := lookupBoxAEADSuiteCore(aeadID)
	if !ok {
		return false, false
	}
	if ptLen > spec.MaxPlaintext || aadLen > spec.MaxAAD {
		return true, false
	}
	return true, true
}

/*@
requires 0 <= aadLen
ensures  supported == validBoxAEADIDCore(aeadID)
ensures  !supported ==> (!ctOK && !withinLimits)
ensures  (supported && !ctOK) ==> !withinLimits
ensures  withinLimits ==> (supported && ctOK && ctLen >= 32)
@*/

func validateOpenCiphertextLenCore(aeadID uint16, ctLen int, aadLen uint64) (supported bool, ctOK bool, withinLimits bool) {
	spec, ok := lookupBoxAEADSuiteCore(aeadID)
	if !ok {
		return false, false, false
	}
	if ctLen < spec.TagSize {
		return true, false, false
	}
	pt := uint64(ctLen - spec.TagSize) //nolint:gosec // ctLen >= spec.TagSize >= 32
	if pt > spec.MaxPlaintext || aadLen > spec.MaxAAD {
		return true, true, false
	}
	return true, true, true
}

/*@
requires true
ensures  ok ==> (0 <= origTagStart && origTagStart + coreOrigTagSize == ctAndOrigEnd && ctAndOrigEnd == ctxTagStart && ctxTagStart + coreCTXTagSize == ctLen)
ensures  !ok ==> (ctAndOrigEnd == 0 && origTagStart == 0 && ctxTagStart == 0)
@*/

func splitCTXDeriveLayoutCore(aeadID uint16, ctLen int) (ctAndOrigEnd int, origTagStart int, ctxTagStart int, ok bool) {
	spec, valid := lookupBoxAEADSuiteCore(aeadID)
	if !valid || !spec.UsesCTX || ctLen < coreOrigTagSize+coreCTXTagSize {
		return 0, 0, 0, false
	}
	ctAndOrigEnd = ctLen - coreCTXTagSize
	origTagStart = ctAndOrigEnd - coreOrigTagSize
	ctxTagStart = ctAndOrigEnd
	return ctAndOrigEnd, origTagStart, ctxTagStart, true
}

/*@
requires 0 <= maxFramePayload
ensures  !supported ==> !ok
ensures  ok ==> (supported && validStreamCoreState(st))
ensures  ok ==> (st.AEADID == aeadID && st.Epoch == 0 && st.Seq == 0 && st.EpochBytes == 0 && !st.LastWasRekey && !st.FinalSeen && !st.Closed)
ensures  ok ==> (st.MaxFramePayload == maxFramePayload && int(st.MaxFramePayload) + coreFrameHeaderSize + st.TagSize <= coreMaxInt32)
@*/

func initStreamCoreState(aeadID uint16, maxFramePayload uint32) (st streamCoreState, supported bool, ok bool) {
	spec, valid := lookupBoxAEADSuiteCore(aeadID)
	if !valid || !spec.StreamAllowed {
		return streamCoreState{}, false, false
	}
	maxAllowed := coreMaxStreamPayload48
	if spec.TagSize == 32 {
		maxAllowed = coreMaxStreamPayload32
	}
	if maxFramePayload > maxAllowed {
		return streamCoreState{}, true, false
	}
	return streamCoreState{
		AEADID:          aeadID,
		NoncePrefixLen:  spec.NoncePrefixLen,
		TagSize:         spec.TagSize,
		AutoRekeyAt:     spec.AutoRekeyAt,
		AutoRekeyBytes:  spec.AutoRekeyBytes,
		MaxFramePayload: maxFramePayload,
		Epoch:           0,
		Seq:             0,
		EpochBytes:      0,
		LastWasRekey:    false,
		FinalSeen:       false,
		Closed:          false,
	}, true, true
}

/*@
requires true
ensures  frameType == coreFrameData ==> ok == (payloadLen > 0)
ensures  frameType == coreFrameFinal ==> ok == (payloadLen >= 0)
ensures  frameType == coreFrameRekey ==> ok == (payloadLen == 0)
ensures  frameType == coreFrameDelegate ==> ok == (allowDelegate && payloadLen > 0)
ensures  !validStreamFrameTypeCore(frameType) ==> !ok
@*/

func frameLenAllowedCore(frameType uint8, payloadLen int, allowDelegate bool) (ok bool) {
	if payloadLen < 0 {
		return false
	}
	if frameType == coreFrameData {
		return payloadLen > 0
	}
	if frameType == coreFrameFinal {
		return true
	}
	if frameType == coreFrameRekey {
		return payloadLen == 0
	}
	if frameType == coreFrameDelegate {
		return allowDelegate && payloadLen > 0
	}
	return false
}

/*@
requires 0 <= st.MaxFramePayload && 0 <= st.Epoch && 0 <= st.Seq
ensures  ok ==> (streamActiveCore(st) && validStreamFrameTypeCore(frameType) && 0 <= payloadLen && payloadLen <= int(st.MaxFramePayload))
ensures  ok ==> (int(ptLen) == payloadLen && wireTotal == coreFrameHeaderSize + payloadLen + st.TagSize && wireTotal <= coreMaxInt32)
ensures  (frameType == coreFrameRekey && (st.LastWasRekey || st.Epoch >= coreMaxUint64)) ==> !ok
ensures  ((frameType == coreFrameData || frameType == coreFrameDelegate) && st.Seq >= coreMaxUint64) ==> !ok
ensures  !ok ==> (ptLen == 0 && wireTotal == 0)
@*/

func validateWriteFrameCore(st streamCoreState, frameType uint8, payloadLen int) (ptLen uint32, wireTotal int, ok bool) {
	if !streamActiveCore(st) || !streamCountersCanAdvanceCore(st, frameType) {
		return uint32(0), 0, false
	}
	if payloadLen < 0 || payloadLen > int(st.MaxFramePayload) {
		return uint32(0), 0, false
	}
	if !frameLenAllowedCore(frameType, payloadLen, true) {
		return uint32(0), 0, false
	}
	return uint32(payloadLen), coreFrameHeaderSize + payloadLen + st.TagSize, true //nolint:gosec // bounded by st.MaxFramePayload <= MaxInt32
}

/*@
requires acc(dst)
ensures  acc(dst)
ensures  ok == validStreamFrameTypeCore(frameType)
ensures  ok ==> dst[4] == byte(frameType)
@*/

func encodeStreamFrameHeaderCore(dst *[coreFrameHeaderSize]byte, ptLen uint32, frameType uint8) (ok bool) {
	if !validStreamFrameTypeCore(frameType) {
		return false
	}
	dst[0] = byte((ptLen >> 24) & 0xFF)
	dst[1] = byte((ptLen >> 16) & 0xFF)
	dst[2] = byte((ptLen >> 8) & 0xFF)
	dst[3] = byte(ptLen & 0xFF)
	dst[4] = byte(frameType)
	return true
}

/*@
requires acc(hdr, 1/8)
ensures  acc(hdr, 1/8)
ensures  ok ==> (0 <= res.PlaintextLen && res.FrameType == uint8(hdr[4]))
@*/

func decodeStreamFrameHeaderCore(hdr *[coreFrameHeaderSize]byte) (res streamFrameHeader, ok bool) {
	b0 := int(hdr[0])
	b1 := int(hdr[1])
	b2 := int(hdr[2])
	b3 := int(hdr[3])
	if b0 < 0 || b0 > 255 || b1 < 0 || b1 > 255 || b2 < 0 || b2 > 255 || b3 < 0 || b3 > 255 {
		return streamFrameHeader{}, false
	}
	ptLen := uint32(b0)*16777216 + uint32(b1)*65536 + uint32(b2)*256 + uint32(b3)
	return streamFrameHeader{
		PlaintextLen: ptLen,
		FrameType:    uint8(hdr[4]),
	}, true
}

/*@
requires 0 <= st.MaxFramePayload && 0 <= hdr.PlaintextLen && 0 <= st.Epoch && 0 <= st.Seq
ensures  ok ==> (streamActiveCore(st) && validStreamFrameTypeCore(hdr.FrameType))
ensures  ok ==> (hdr.PlaintextLen <= st.MaxFramePayload && ctLen == int(hdr.PlaintextLen) + st.TagSize && st.TagSize <= ctLen && ctLen <= coreMaxInt32 - coreFrameHeaderSize)
ensures  (hdr.FrameType == coreFrameRekey && (st.LastWasRekey || st.Epoch >= coreMaxUint64)) ==> !ok
ensures  ((hdr.FrameType == coreFrameData || hdr.FrameType == coreFrameDelegate) && st.Seq >= coreMaxUint64) ==> !ok
ensures  (hdr.FrameType != coreFrameRekey && needsAutoRekeyCore(st)) ==> !ok
ensures  !ok ==> ctLen == 0
@*/

func validateReadFrameHeaderCore(st streamCoreState, hdr streamFrameHeader, allowDelegate bool) (ctLen int, ok bool) {
	if !streamActiveCore(st) || hdr.PlaintextLen > st.MaxFramePayload {
		return 0, false
	}
	if !frameLenAllowedCore(hdr.FrameType, int(hdr.PlaintextLen), allowDelegate) {
		return 0, false
	}
	if !streamCountersCanAdvanceCore(st, hdr.FrameType) {
		return 0, false
	}
	if hdr.FrameType != coreFrameRekey && needsAutoRekeyCore(st) {
		return 0, false
	}
	return int(hdr.PlaintextLen) + st.TagSize, true
}

/*@
requires acc(dst) && acc(prefix, 1/8)
ensures  acc(dst) && acc(prefix, 1/8)
ensures  ok == ((params.PrefixLen == 15 || params.PrefixLen == 23) && validStreamFrameTypeCore(params.FrameType))
ensures  ok ==> (nonceLen == params.PrefixLen + 9 && (nonceLen == 24 || nonceLen == 32))
ensures  ok ==> dst[params.PrefixLen+8] == byte(params.FrameType)
ensures  ok ==> forall k int :: 0 <= k && k < params.PrefixLen ==> dst[k] == prefix[k]
ensures  ok ==> forall k int :: nonceLen <= k && k < 32 ==> dst[k] == 0
ensures  !ok ==> nonceLen == 0
@*/

func buildStreamNonceCore(dst *[32]byte, prefix *[coreMaxNoncePrefix]byte, params streamNonceParams) (nonceLen int, ok bool) {
	pLen := params.PrefixLen
	if (pLen != 15 && pLen != 23) || !validStreamFrameTypeCore(params.FrameType) {
		return 0, false
	}
	//@ invariant 0 <= i && i <= 32 && acc(dst) && acc(prefix, 1/8)
	//@ invariant forall k int :: 0 <= k && k < i ==> dst[k] == 0
	for i := 0; i < 32; {
		dst[i] = 0
		i++
	}
	//@ invariant 0 <= j && j <= pLen && acc(dst) && acc(prefix, 1/8)
	//@ invariant forall k int :: 0 <= k && k < j ==> dst[k] == prefix[k]
	//@ invariant forall k int :: pLen <= k && k < 32 ==> dst[k] == 0
	for j := 0; j < pLen; {
		dst[j] = prefix[j]
		j++
	}
	seqNum := params.Seq
	dst[pLen] = byte((seqNum >> 56) & 0xFF)
	dst[pLen+1] = byte((seqNum >> 48) & 0xFF)
	dst[pLen+2] = byte((seqNum >> 40) & 0xFF)
	dst[pLen+3] = byte((seqNum >> 32) & 0xFF)
	dst[pLen+4] = byte((seqNum >> 24) & 0xFF)
	dst[pLen+5] = byte((seqNum >> 16) & 0xFF)
	dst[pLen+6] = byte((seqNum >> 8) & 0xFF)
	dst[pLen+7] = byte(seqNum & 0xFF)
	dst[pLen+8] = byte(params.FrameType)
	return pLen + 9, true
}

/*@
requires acc(dst)
ensures  acc(dst)
ensures  ok == validStreamFrameTypeCore(params.FrameType)
ensures  ok ==> dst[16] == byte(params.FrameType)
@*/

func buildStreamFrameAADHeaderCore(dst *[coreFrameAADHeaderLen]byte, params streamAADParams) (ok bool) {
	if !validStreamFrameTypeCore(params.FrameType) {
		return false
	}
	epoch := params.Epoch
	seqNum := params.Seq
	ptLen := params.PTLen
	dst[0] = byte((epoch >> 56) & 0xFF)
	dst[1] = byte((epoch >> 48) & 0xFF)
	dst[2] = byte((epoch >> 40) & 0xFF)
	dst[3] = byte((epoch >> 32) & 0xFF)
	dst[4] = byte((epoch >> 24) & 0xFF)
	dst[5] = byte((epoch >> 16) & 0xFF)
	dst[6] = byte((epoch >> 8) & 0xFF)
	dst[7] = byte(epoch & 0xFF)
	dst[8] = byte((seqNum >> 56) & 0xFF)
	dst[9] = byte((seqNum >> 48) & 0xFF)
	dst[10] = byte((seqNum >> 40) & 0xFF)
	dst[11] = byte((seqNum >> 32) & 0xFF)
	dst[12] = byte((seqNum >> 24) & 0xFF)
	dst[13] = byte((seqNum >> 16) & 0xFF)
	dst[14] = byte((seqNum >> 8) & 0xFF)
	dst[15] = byte(seqNum & 0xFF)
	dst[16] = byte(params.FrameType)
	dst[17] = byte((ptLen >> 24) & 0xFF)
	dst[18] = byte((ptLen >> 16) & 0xFF)
	dst[19] = byte((ptLen >> 8) & 0xFF)
	dst[20] = byte(ptLen & 0xFF)
	return true
}

/*@
requires 0 <= epochBytes && 0 <= autoRekeyBytes && 0 <= ptLen
ensures  autoRekeyBytes == 0 ==> nextBytes == epochBytes
ensures  (autoRekeyBytes != 0 && epochBytes <= coreMaxUint64 - uint64(ptLen)) ==> nextBytes == epochBytes + uint64(ptLen)
ensures  (autoRekeyBytes != 0 && epochBytes > coreMaxUint64 - uint64(ptLen)) ==> nextBytes == coreMaxUint64
@*/

func advanceEpochBytesCore(epochBytes uint64, autoRekeyBytes uint64, ptLen uint32) (nextBytes uint64) {
	if autoRekeyBytes == 0 {
		return epochBytes
	}
	if epochBytes > coreMaxUint64-uint64(ptLen) {
		return coreMaxUint64
	}
	return epochBytes + uint64(ptLen)
}

/*@
requires 0 <= st.Epoch && 0 <= st.Seq && 0 <= st.MaxFramePayload && 0 <= st.EpochBytes && 0 <= st.AutoRekeyBytes && 0 <= ptLen
ensures  !ok ==> (next.Closed && destroyState && !rotateKey)
ensures  (ok && frameType == coreFrameRekey) ==> (rotateKey && !destroyState && next.Epoch == st.Epoch + 1 && next.Seq == 0 && next.EpochBytes == 0 && next.LastWasRekey && !next.FinalSeen && !next.Closed)
ensures  (ok && frameType == coreFrameFinal) ==> (!rotateKey && destroyState && next.FinalSeen && next.Closed && !next.LastWasRekey)
ensures  (ok && (frameType == coreFrameData || frameType == coreFrameDelegate)) ==> (!rotateKey && !destroyState && next.Epoch == st.Epoch && next.Seq == st.Seq + 1 && !next.LastWasRekey && !next.FinalSeen && !next.Closed)
ensures  (ok && (frameType == coreFrameData || frameType == coreFrameDelegate) && st.AutoRekeyBytes == 0) ==> next.EpochBytes == st.EpochBytes
ensures  (ok && (frameType == coreFrameData || frameType == coreFrameDelegate) && st.AutoRekeyBytes != 0 && st.EpochBytes <= coreMaxUint64 - uint64(ptLen)) ==> next.EpochBytes == st.EpochBytes + uint64(ptLen)
ensures  (ok && (frameType == coreFrameData || frameType == coreFrameDelegate) && st.AutoRekeyBytes != 0 && st.EpochBytes > coreMaxUint64 - uint64(ptLen)) ==> next.EpochBytes == coreMaxUint64
@*/

func stepStreamAfterFrameCore(st streamCoreState, frameType uint8, ptLen uint32) (next streamCoreState, rotateKey bool, destroyState bool, ok bool) {
	if !streamActiveCore(st) || !validStreamFrameTypeCore(frameType) {
		closed := st
		closed.Closed = true
		return closed, false, true, false
	}
	if frameType == coreFrameRekey {
		if st.LastWasRekey || st.Epoch >= coreMaxUint64 {
			closed := st
			closed.Closed = true
			return closed, false, true, false
		}
		next = st
		next.Epoch = st.Epoch + 1
		next.Seq = 0
		next.EpochBytes = 0
		next.LastWasRekey = true
		return next, true, false, true
	}
	if frameType == coreFrameFinal {
		next = st
		next.LastWasRekey = false
		next.FinalSeen = true
		next.Closed = true
		return next, false, true, true
	}
	if st.Seq >= coreMaxUint64 {
		closed := st
		closed.Closed = true
		return closed, false, true, false
	}
	next = st
	next.LastWasRekey = false
	next.Seq = st.Seq + 1
	next.EpochBytes = advanceEpochBytesCore(st.EpochBytes, st.AutoRekeyBytes, ptLen)
	return next, false, false, true
}
