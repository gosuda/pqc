package wire

import (
	"slices"

	"gosuda.org/pqc"
)

// StartHeader is the fixed 2-byte v3 prefix bound into cascade transcripts and AEAD AAD.
type StartHeader struct {
	Version uint8
	Mode    pqc.Mode
	SuiteID pqc.SuiteID
}

// EncodeStartHeader packs h into a 2-byte v3 StartHeader array.
func EncodeStartHeader(h StartHeader) [StartHeaderSize]byte {
	return encodeStartHeaderBytes(h.Version, uint8(h.Mode), uint16(h.SuiteID))
}

// DecodeStartHeader parses and validates the 2-byte v3 StartHeader prefix of b.
func DecodeStartHeader(b []byte) (StartHeader, pqc.SuiteSpec, error) {
	info, err := pqc.InspectPacket(b)
	if err != nil {
		return StartHeader{}, pqc.SuiteSpec{}, err
	}
	return StartHeader{
		Version: info.Version,
		Mode:    info.Mode,
		SuiteID: info.SuiteID,
	}, info.Spec, nil
}

// DecodeStartHeaderFor parses a 2-byte v3 StartHeader and verifies it matches expectedMode and expectedSuite.
func DecodeStartHeaderFor(b []byte, expectedMode pqc.Mode, expectedSuite pqc.SuiteID) (StartHeader, pqc.SuiteSpec, error) {
	h, spec, err := DecodeStartHeader(b)
	if err != nil {
		return StartHeader{}, pqc.SuiteSpec{}, err
	}
	if code := validateStartHeaderMatch(uint8(h.Mode), uint8(expectedMode), uint16(h.SuiteID), uint16(expectedSuite)); code != wireErrOK {
		return StartHeader{}, pqc.SuiteSpec{}, wireErrorFromCode(code)
	}
	return h, spec, nil
}

// DecodeStartHeaderForModes parses a 2-byte v3 StartHeader and verifies expectedSuite
// plus membership of h.Mode in allowedModes.
func DecodeStartHeaderForModes(b []byte, expectedSuite pqc.SuiteID, allowedModes ...pqc.Mode) (StartHeader, pqc.SuiteSpec, error) {
	h, spec, err := DecodeStartHeader(b)
	if err != nil {
		return StartHeader{}, pqc.SuiteSpec{}, err
	}
	if h.SuiteID != expectedSuite {
		return StartHeader{}, pqc.SuiteSpec{}, pqc.ErrSuiteMismatch
	}
	if !slices.Contains(allowedModes, h.Mode) {
		return StartHeader{}, pqc.SuiteSpec{}, pqc.ErrOpenFailed
	}
	return h, spec, nil
}

// ValidateSingleHeader parses a single-shot v3 StartHeader and enforces ModeSingle and expectedSuite.
func ValidateSingleHeader(b []byte, expectedSuite pqc.SuiteID) (StartHeader, pqc.SuiteSpec, error) {
	if _, ok := pqc.LookupSuiteSpec(expectedSuite); !ok {
		return StartHeader{}, pqc.SuiteSpec{}, pqc.ErrUnsupportedSuite
	}
	return DecodeStartHeaderFor(b, pqc.ModeSingle, expectedSuite)
}

// KeyHeader is the fixed 2-byte v3 prefix of a serialized key.
type KeyHeader struct {
	Version uint8
	KeyKind pqc.KeyKind
	SuiteID pqc.SuiteID
}

// EncodeKeyHeader packs kh into a 2-byte v3 KeyHeader array.
func EncodeKeyHeader(kh KeyHeader) [KeyHeaderSize]byte {
	return encodeKeyHeaderBytes(kh.Version, uint8(kh.KeyKind), uint16(kh.SuiteID))
}

// DecodeKeyHeader validates a 2-byte v3 KeyHeader and returns a subslice of b containing the raw key bytes.
func DecodeKeyHeader(b []byte, expectedKind pqc.KeyKind, expectedSuite pqc.SuiteID) ([]byte, error) {
	off, code := validateKeyHeaderCore(b, pqc.WireVersion, uint8(expectedKind), uint16(expectedSuite))
	if code != wireErrOK {
		if code == wireErrSuiteMismatch && len(b) >= KeyHeaderSize {
			if _, ok := pqc.LookupSuiteSpec(pqc.SuiteID(b[1])); !ok {
				return nil, pqc.ErrUnsupportedSuite
			}
		}
		return nil, wireErrorFromCode(code)
	}
	return b[off:], nil
}

// AppendLP16 appends uint16_be(len(data)) || data to dst.
func AppendLP16(dst, data []byte) ([]byte, error) {
	lenBuf, ok := encodeLP16Header(len(data))
	if !ok {
		return nil, pqc.ErrInvalidInput
	}
	dst = append(dst, lenBuf[:]...)
	return append(dst, data...), nil
}

// AppendLP64 appends uint64_be(len(data)) || data to dst.
func AppendLP64(dst, data []byte) []byte {
	lenBuf := encodeLP64Header(uint64(len(data)))
	dst = append(dst, lenBuf[:]...)
	return append(dst, data...)
}

// DecodeU16BE decodes a big-endian uint16 from the start of b using the verified wire core.
func DecodeU16BE(b []byte) (uint16, bool) {
	return decodeU16BE(b, 0)
}

// StreamHeaderResult holds parsed fields of a validated OAE2 STREAM header.
// EncOrSalt aliases the input slice passed to ValidateStreamHeader.
type StreamHeaderResult struct {
	Header    StartHeader
	Spec      pqc.SuiteSpec
	EncOrSalt []byte
	ChunkSize uint32
	TotalLen  int
}

// ValidateStreamHeader validates a v3 StreamHeader [StartHeader(2B) | EncOrSalt | ChunkSize(4B BE)].
// The returned EncOrSalt slice aliases b; callers must copy it if b is mutated later.
func ValidateStreamHeader(b []byte) (StreamHeaderResult, error) {
	h, spec, err := DecodeStartHeader(b)
	if err != nil {
		return StreamHeaderResult{}, err
	}
	return validateDecodedStreamHeader(b, h, spec)
}

// ValidateStreamHeaderFor validates a v3 StreamHeader and enforces expectedMode and expectedSuite.
func ValidateStreamHeaderFor(b []byte, expectedMode pqc.Mode, expectedSuite pqc.SuiteID) (StreamHeaderResult, error) {
	h, spec, err := DecodeStartHeaderFor(b, expectedMode, expectedSuite)
	if err != nil {
		return StreamHeaderResult{}, err
	}
	return validateDecodedStreamHeader(b, h, spec)
}

func validateDecodedStreamHeader(b []byte, h StartHeader, spec pqc.SuiteSpec) (StreamHeaderResult, error) {
	encStart, encEnd, totalLen, chunkSize, code := validateStreamHeaderBounds(b, streamHeaderParams{
		family:        uint8(spec.Family),
		hdrMode:       uint8(h.Mode),
		modeSupported: spec.SupportsMode(h.Mode),
		isAuthStream:  spec.Family == pqc.FamilyAuthBox,
		encOrSaltSize: spec.EncOrSaltSize,
	})
	if code != wireErrOK {
		return StreamHeaderResult{}, wireErrorFromCode(code)
	}
	return StreamHeaderResult{
		Header:    h,
		Spec:      spec,
		EncOrSalt: b[encStart:encEnd],
		ChunkSize: chunkSize,
		TotalLen:  totalLen,
	}, nil
}

func wireErrorFromCode(code uint8) error {
	switch code {
	case wireErrInvalidKey:
		return pqc.ErrInvalidKey
	case wireErrSuiteMismatch:
		return pqc.ErrSuiteMismatch
	case wireErrUnsupportedSuite:
		return pqc.ErrUnsupportedSuite
	case wireErrTruncatedStream:
		return pqc.ErrTruncatedStream
	default:
		return pqc.ErrOpenFailed
	}
}
