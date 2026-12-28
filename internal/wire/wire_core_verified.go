package wire

// Layer 1 Gobra-verified wire v2 2-byte header encoding, version/mode/key-kind/suite
// validation, length-prefix encoding, and STREAM framing offset/chunk-size bounds core.

const (
	// StartHeaderSize is the fixed 2-byte length of a WireVersion v2 StartHeader.
	StartHeaderSize = 2
	// KeyHeaderSize is the fixed 2-byte length of a WireVersion v2 KeyHeader.
	KeyHeaderSize = 2
	// MinChunkSize is the minimum allowed STREAM chunk size for secretbox and sealbox (1 KiB).
	MinChunkSize = 1024
	// MinAuthStreamChunkSize is the minimum allowed STREAM chunk size for authbox (64 KiB).
	MinAuthStreamChunkSize = 65536
	// MaxChunkSize is the maximum allowed STREAM chunk size (1 MiB).
	MaxChunkSize = 1 << 20

	wireMaxLP16Len = 65535

	wireMaxNibble    uint8 = 15
	wireMinSuiteByte uint8 = 0x01
	wireMaxSuiteByte uint8 = 0xEF
	wireMinKeyKind   uint8 = 0x01
	wireMaxKeyKind   uint8 = 0x09

	wireFamilySecretBox uint8 = 1
	wireFamilySealBox   uint8 = 3
	wireFamilyAuthBox   uint8 = 4

	wireModeStream         uint8 = 0x1
	wireModeStreamDelegate uint8 = 0x2
	wireModeStreamPSK      uint8 = 0x3

	wireErrOK               uint8 = 0
	wireErrInvalidKey       uint8 = 1
	wireErrSuiteMismatch    uint8 = 2
	wireErrOpenFailed       uint8 = 3
	wireErrUnsupportedSuite uint8 = 4
	wireErrTruncatedStream  uint8 = 5
)

/*@
requires 0 <= version && 0 <= mode && 0 <= suiteID
ensures  int(out[0]) == int(version%16)*16+int(mode%16)
ensures  int(out[0])/16 == int(version%16) && int(out[0])%16 == int(mode%16)
ensures  int(out[1]) == int(suiteID%256)
@*/

func encodeStartHeaderBytes(version, mode uint8, suiteID uint16) (out [StartHeaderSize]byte) {
	v := version % 16
	m := mode % 16
	out[0] = v*16 + m
	out[1] = byte(suiteID % 256)
	return out
}

/*@
requires 0 <= version && 0 <= keyKind && 0 <= suiteID
ensures  int(out[0]) == int(version%16)*16+int(keyKind%16)
ensures  int(out[0])/16 == int(version%16) && int(out[0])%16 == int(keyKind%16)
ensures  int(out[1]) == int(suiteID%256)
@*/

func encodeKeyHeaderBytes(version, keyKind uint8, suiteID uint16) (out [KeyHeaderSize]byte) {
	v := version % 16
	k := keyKind % 16
	out[0] = v*16 + k
	out[1] = byte(suiteID % 256)
	return out
}

/*@
pure
decreases
@*/

func isValidBoxStreamModeCore(family uint8, mode uint8) bool {
	return (family == wireFamilySecretBox && mode == wireModeStream) ||
		(family == wireFamilySealBox && (mode == wireModeStream || mode == wireModeStreamPSK)) ||
		(family == wireFamilyAuthBox && (mode == wireModeStream || mode == wireModeStreamDelegate))
}

/*@
requires forall i int :: 0 <= i && i < len(b) ==> acc(&b[i], 1/8)
ensures  forall i int :: 0 <= i && i < len(b) ==> acc(&b[i], 1/8)
ensures  ok ==> (0 <= off && off+2 <= len(b) && int(val) == int(b[off])*256+int(b[off+1]))
ensures  !ok ==> ((off < 0 || off+2 > len(b)) && val == 0)
@*/

func decodeU16BE(b []byte, off int) (val uint16, ok bool) {
	if off < 0 || off > len(b)-2 {
		return uint16(0), false
	}
	return uint16(b[off])*256 + uint16(b[off+1]), true
}

/*@
requires forall i int :: 0 <= i && i < len(b) ==> acc(&b[i], 1/8)
ensures  forall i int :: 0 <= i && i < len(b) ==> acc(&b[i], 1/8)
ensures  ok ==> (0 <= off && off+4 <= len(b) && int(val) == int(b[off])*16777216+int(b[off+1])*65536+int(b[off+2])*256+int(b[off+3]))
ensures  !ok ==> ((off < 0 || off+4 > len(b)) && val == 0)
@*/

func decodeU32BE(b []byte, off int) (val uint32, ok bool) {
	if off < 0 || off > len(b)-4 {
		return uint32(0), false
	}
	v := uint32(b[off])*16777216 + uint32(b[off+1])*65536 + uint32(b[off+2])*256 + uint32(b[off+3])
	return v, true
}

/*@
requires true
ensures  gotSuite != expectedSuite ==> errCode == wireErrSuiteMismatch
ensures  (gotSuite == expectedSuite && gotMode != expectedMode) ==> errCode == wireErrOpenFailed
ensures  (gotSuite == expectedSuite && gotMode == expectedMode) ==> errCode == wireErrOK
@*/

func validateStartHeaderMatch(gotMode, expectedMode uint8, gotSuite, expectedSuite uint16) (errCode uint8) {
	if gotSuite != expectedSuite {
		return wireErrSuiteMismatch
	}
	if gotMode != expectedMode {
		return wireErrOpenFailed
	}
	return wireErrOK
}

/*@
pure
decreases
@*/

func validKeyKindByteCore(k uint8) bool {
	return wireMinKeyKind <= k && k <= wireMaxKeyKind
}

/*@
pure
decreases
@*/

func validSuiteByteCore(s uint8) bool {
	return wireMinSuiteByte <= s && s <= wireMaxSuiteByte
}

/*@
requires forall i int :: 0 <= i && i < len(b) ==> acc(&b[i], 1/8)
ensures  forall i int :: 0 <= i && i < len(b) ==> acc(&b[i], 1/8)
ensures  errCode == wireErrOK ==> (len(b) >= KeyHeaderSize && payloadOff == KeyHeaderSize && b[0]/16 == byte(expectedVersion) && b[0]%16 == byte(expectedKind) && validKeyKindByteCore(b[0]%16) && validSuiteByteCore(b[1]) && uint16(b[1]) == expectedSuite)
ensures  errCode != wireErrOK ==> (payloadOff == 0 && (errCode == wireErrInvalidKey || errCode == wireErrSuiteMismatch || errCode == wireErrUnsupportedSuite))
@*/

func validateKeyHeaderCore(b []byte, expectedVersion, expectedKind uint8, expectedSuite uint16) (payloadOff int, errCode uint8) {
	if len(b) < KeyHeaderSize || expectedVersion > wireMaxNibble {
		return 0, wireErrInvalidKey
	}
	ver := b[0] / 16
	kind := b[0] % 16
	if ver != expectedVersion || !validKeyKindByteCore(kind) || kind != expectedKind {
		return 0, wireErrInvalidKey
	}
	suiteByte := b[1]
	if !validSuiteByteCore(suiteByte) {
		return 0, wireErrUnsupportedSuite
	}
	if uint16(suiteByte) != expectedSuite {
		return 0, wireErrSuiteMismatch
	}
	return KeyHeaderSize, wireErrOK
}

/*@
requires true
ensures  isAuthStream ==> minSize == uint32(MinAuthStreamChunkSize)
ensures  !isAuthStream ==> minSize == uint32(MinChunkSize)
@*/

func minStreamChunkSize(isAuthStream bool) (minSize uint32) {
	if isAuthStream {
		return uint32(MinAuthStreamChunkSize)
	}
	return uint32(MinChunkSize)
}

/*@
pure
decreases
@*/

func validStreamChunkSize(isAuthStream bool, chunkSize uint32) bool {
	return ((isAuthStream && chunkSize >= uint32(MinAuthStreamChunkSize)) || (!isAuthStream && chunkSize >= uint32(MinChunkSize))) && chunkSize <= uint32(MaxChunkSize)
}

type streamHeaderParams struct {
	family        uint8
	hdrMode       uint8
	modeSupported bool
	isAuthStream  bool
	encOrSaltSize int
}

/*@
requires forall i int :: 0 <= i && i < len(b) ==> acc(&b[i], 1/8)
ensures  forall i int :: 0 <= i && i < len(b) ==> acc(&b[i], 1/8)
ensures  errCode == wireErrOK ==> (p.modeSupported && isValidBoxStreamModeCore(p.family, p.hdrMode) && 0 <= p.encOrSaltSize && p.encOrSaltSize <= MaxChunkSize)
ensures  errCode == wireErrOK ==> (encStart == StartHeaderSize && encEnd == StartHeaderSize+p.encOrSaltSize && totalLen == encEnd+4 && totalLen <= len(b))
ensures  errCode == wireErrOK ==> validStreamChunkSize(p.isAuthStream, chunkSize)
ensures  errCode != wireErrOK ==> (encStart == 0 && encEnd == 0 && totalLen == 0 && chunkSize == 0)
ensures  (!p.modeSupported || p.encOrSaltSize < 0 || p.encOrSaltSize > MaxChunkSize) ==> errCode == wireErrUnsupportedSuite
ensures  (p.modeSupported && 0 <= p.encOrSaltSize && p.encOrSaltSize <= MaxChunkSize && !isValidBoxStreamModeCore(p.family, p.hdrMode)) ==> errCode == wireErrOpenFailed
@*/

func validateStreamHeaderBounds(b []byte, p streamHeaderParams) (encStart, encEnd, totalLen int, chunkSize uint32, errCode uint8) {
	if !p.modeSupported || p.encOrSaltSize < 0 || p.encOrSaltSize > MaxChunkSize {
		return 0, 0, 0, uint32(0), wireErrUnsupportedSuite
	}
	if !isValidBoxStreamModeCore(p.family, p.hdrMode) {
		return 0, 0, 0, uint32(0), wireErrOpenFailed
	}
	eEnd := StartHeaderSize + p.encOrSaltSize
	tLen := eEnd + 4
	if len(b) < tLen {
		return 0, 0, 0, uint32(0), wireErrTruncatedStream
	}
	cs, ok := decodeU32BE(b, eEnd)
	if !ok {
		return 0, 0, 0, uint32(0), wireErrTruncatedStream
	}
	if !validStreamChunkSize(p.isAuthStream, cs) {
		return 0, 0, 0, uint32(0), wireErrOpenFailed
	}
	return StartHeaderSize, eEnd, tLen, cs, wireErrOK
}

/*@
pure
decreases
@*/

func validLP16Len(n int) bool {
	return n >= 0 && n <= wireMaxLP16Len
}

/*@
requires true
ensures  ok ==> (validLP16Len(n) && int(hdr[0])*256+int(hdr[1]) == n)
ensures  !ok ==> (!validLP16Len(n) && hdr[0] == 0 && hdr[1] == 0)
@*/

func encodeLP16Header(n int) (hdr [2]byte, ok bool) {
	if !validLP16Len(n) {
		return hdr, false
	}
	hdr[0] = byte(n / 256) //nolint:gosec // n in [0, 65535]
	hdr[1] = byte(n % 256) //nolint:gosec // n in [0, 65535]
	return hdr, true
}

/*@
requires 0 <= n
ensures  n == 0 ==> forall k int :: 0 <= k && k < 8 ==> hdr[k] == 0
@*/

func encodeLP64Header(n uint64) (hdr [8]byte) {
	rem := n
	//@ invariant -1 <= i && i <= 7 && 0 <= rem
	//@ invariant n == 0 ==> (rem == 0 && forall k int :: i < k && k < 8 ==> hdr[k] == 0)
	for i := 7; i >= 0; {
		hdr[i] = byte(rem % 256)
		rem = rem / 256
		i--
	}
	return hdr
}
