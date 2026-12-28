package wire

// Layer 1 Gobra-verified wire header encoding, magic/version/kind/suite validation,
// length-prefix encoding, and STREAM framing offset/chunk-size bounds core.

const (
	// FixedHeaderSize is the byte length of a GPQC fixed header.
	FixedHeaderSize = 9
	// KeyHeaderSize is the byte length of a GPQK key serialization header.
	KeyHeaderSize = 8
	// MinChunkSize is the minimum allowed STREAM chunk size for secretstream and sealstream (1 KiB).
	MinChunkSize = 1024
	// MinAuthStreamChunkSize is the minimum allowed STREAM chunk size for authstream (64 KiB).
	MinAuthStreamChunkSize = 65536
	// MaxChunkSize is the maximum allowed STREAM chunk size (1 MiB).
	MaxChunkSize = 1 << 20

	wireMaxLP16Len = 65535

	magicPacket0 byte = 'G'
	magicPacket1 byte = 'P'
	magicPacket2 byte = 'Q'
	magicPacket3 byte = 'C'

	magicKey0 byte = 'G'
	magicKey1 byte = 'P'
	magicKey2 byte = 'Q'
	magicKey3 byte = 'K'

	wireErrOK               uint8 = 0
	wireErrInvalidKey       uint8 = 1
	wireErrSuiteMismatch    uint8 = 2
	wireErrOpenFailed       uint8 = 3
	wireErrUnsupportedSuite uint8 = 4
	wireErrTruncatedStream  uint8 = 5
)

/*@
requires true
ensures  out[0] == magicPacket0 && out[1] == magicPacket1 && out[2] == magicPacket2 && out[3] == magicPacket3
ensures  out[4] == byte(version) && out[5] == byte(kind) && out[8] == byte(flags)
ensures  int(out[6])*256+int(out[7]) == int(suiteID)
@*/

func encodeFixedHeaderBytes(version, kind uint8, suiteID uint16, flags uint8) (out [FixedHeaderSize]byte) {
	out[0] = magicPacket0
	out[1] = magicPacket1
	out[2] = magicPacket2
	out[3] = magicPacket3
	out[4] = byte(version)
	out[5] = byte(kind)
	out[6] = byte(suiteID / 256) //nolint:gosec // high byte in [0, 255]
	out[7] = byte(suiteID % 256)
	out[8] = byte(flags)
	return out
}

/*@
requires true
ensures  out[0] == magicKey0 && out[1] == magicKey1 && out[2] == magicKey2 && out[3] == magicKey3
ensures  out[4] == byte(version) && out[5] == byte(keyKind)
ensures  int(out[6])*256+int(out[7]) == int(suiteID)
@*/

func encodeKeyHeaderBytes(version, keyKind uint8, suiteID uint16) (out [KeyHeaderSize]byte) {
	out[0] = magicKey0
	out[1] = magicKey1
	out[2] = magicKey2
	out[3] = magicKey3
	out[4] = byte(version)
	out[5] = byte(keyKind)
	out[6] = byte(suiteID / 256) //nolint:gosec // high byte in [0, 255]
	out[7] = byte(suiteID % 256)
	return out
}

/*@
requires forall i int :: 0 <= i && i < len(b) ==> acc(&b[i], 1/8)
ensures  forall i int :: 0 <= i && i < len(b) ==> acc(&b[i], 1/8)
ensures  ok ==> (len(b) >= 4 && b[0] == magic[0] && b[1] == magic[1] && b[2] == magic[2] && b[3] == magic[3])
ensures  !ok ==> (len(b) < 4 || b[0] != magic[0] || b[1] != magic[1] || b[2] != magic[2] || b[3] != magic[3])
@*/

func hasMagicBytes(b []byte, magic [4]byte) (ok bool) {
	if len(b) < 4 {
		return false
	}
	return b[0] == magic[0] && b[1] == magic[1] && b[2] == magic[2] && b[3] == magic[3]
}

/*@
requires forall i int :: 0 <= i && i < len(b) ==> acc(&b[i], 1/8)
ensures  forall i int :: 0 <= i && i < len(b) ==> acc(&b[i], 1/8)
ensures  ok ==> (0 <= off && off+2 <= len(b) && int(val) == int(b[off])*256+int(b[off+1]))
ensures  !ok ==> ((off < 0 || off+2 > len(b)) && val == 0)
@*/

func decodeU16BE(b []byte, off int) (val uint16, ok bool) {
	if off < 0 || off > len(b)-2 {
		return 0, false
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
		return 0, false
	}
	v := uint32(b[off])*16777216 + uint32(b[off+1])*65536 + uint32(b[off+2])*256 + uint32(b[off+3])
	return v, true
}

/*@
requires true
ensures  gotSuite != expectedSuite ==> errCode == wireErrSuiteMismatch
ensures  (gotSuite == expectedSuite && gotKind != expectedKind) ==> errCode == wireErrOpenFailed
ensures  (gotSuite == expectedSuite && gotKind == expectedKind) ==> errCode == wireErrOK
@*/

func validateFixedHeaderMatch(gotKind, expectedKind uint8, gotSuite, expectedSuite uint16) (errCode uint8) {
	if gotSuite != expectedSuite {
		return wireErrSuiteMismatch
	}
	if gotKind != expectedKind {
		return wireErrOpenFailed
	}
	return wireErrOK
}

/*@
requires forall i int :: 0 <= i && i < len(b) ==> acc(&b[i], 1/8)
ensures  forall i int :: 0 <= i && i < len(b) ==> acc(&b[i], 1/8)
ensures  errCode == wireErrOK ==> (len(b) >= KeyHeaderSize && payloadOff == KeyHeaderSize && b[0] == magicKey0 && b[1] == magicKey1 && b[2] == magicKey2 && b[3] == magicKey3 && b[4] == byte(expectedVersion) && b[5] == byte(expectedKind) && int(b[6])*256+int(b[7]) == int(expectedSuite))
ensures  errCode != wireErrOK ==> (payloadOff == 0 && (errCode == wireErrInvalidKey || errCode == wireErrSuiteMismatch))
@*/

func validateKeyHeaderCore(b []byte, expectedVersion, expectedKind uint8, expectedSuite uint16) (payloadOff int, errCode uint8) {
	keyMagic := [4]byte{magicKey0, magicKey1, magicKey2, magicKey3}
	if len(b) < KeyHeaderSize || !hasMagicBytes(b, keyMagic) || b[4] != byte(expectedVersion) {
		return 0, wireErrInvalidKey
	}
	if b[5] != byte(expectedKind) {
		return 0, wireErrInvalidKey
	}
	gotSuite, ok := decodeU16BE(b, 6)
	if !ok {
		return 0, wireErrInvalidKey
	}
	if gotSuite != expectedSuite {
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
	hdrKind        uint8
	specStreamKind uint8
	isAuthStream   bool
	encOrSaltSize  int
}

/*@
requires forall i int :: 0 <= i && i < len(b) ==> acc(&b[i], 1/8)
ensures  forall i int :: 0 <= i && i < len(b) ==> acc(&b[i], 1/8)
ensures  errCode == wireErrOK ==> (p.specStreamKind != 0 && p.hdrKind == p.specStreamKind && 0 <= p.encOrSaltSize && p.encOrSaltSize <= MaxChunkSize)
ensures  errCode == wireErrOK ==> (encStart == FixedHeaderSize && encEnd == FixedHeaderSize+p.encOrSaltSize && totalLen == encEnd+4 && totalLen <= len(b))
ensures  errCode == wireErrOK ==> validStreamChunkSize(p.isAuthStream, chunkSize)
ensures  errCode != wireErrOK ==> (encStart == 0 && encEnd == 0 && totalLen == 0 && chunkSize == 0)
@*/

func validateStreamHeaderBounds(b []byte, p streamHeaderParams) (encStart, encEnd, totalLen int, chunkSize uint32, errCode uint8) {
	if p.specStreamKind == 0 || p.hdrKind != p.specStreamKind || p.encOrSaltSize < 0 || p.encOrSaltSize > MaxChunkSize {
		return 0, 0, 0, uint32(0), wireErrUnsupportedSuite
	}
	eEnd := FixedHeaderSize + p.encOrSaltSize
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
	return FixedHeaderSize, eEnd, tLen, cs, wireErrOK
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
requires true
ensures  n == 0 ==> forall k int :: 0 <= k && k < 8 ==> hdr[k] == 0
@*/

func encodeLP64Header(n uint64) (hdr [8]byte) {
	rem := n
	//@ invariant -1 <= i && i <= 7
	//@ invariant n == 0 ==> (rem == 0 && forall k int :: i < k && k < 8 ==> hdr[k] == 0)
	for i := 7; i >= 0; {
		hdr[i] = byte(rem % 256)
		rem = rem / 256
		i--
	}
	return hdr
}
