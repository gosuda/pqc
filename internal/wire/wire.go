package wire

import "gosuda.org/pqc"

// FixedHeader is the 9-byte prefix bound into cascade transcripts and AEAD AAD.
type FixedHeader struct {
	Version uint8
	Kind    pqc.Kind
	SuiteID pqc.SuiteID
	Flags   pqc.Flags
}

// EncodeFixedHeader writes h into a 9-byte array.
func EncodeFixedHeader(h FixedHeader) [FixedHeaderSize]byte {
	return encodeFixedHeaderBytes(h.Version, uint8(h.Kind), uint16(h.SuiteID), uint8(h.Flags))
}

// DecodeFixedHeader parses and validates the 9-byte GPQC fixed header prefix of b.
func DecodeFixedHeader(b []byte) (FixedHeader, pqc.SuiteSpec, error) {
	info, err := pqc.InspectPacket(b)
	if err != nil {
		return FixedHeader{}, pqc.SuiteSpec{}, err
	}
	return FixedHeader{
		Version: info.Version,
		Kind:    info.Kind,
		SuiteID: info.SuiteID,
		Flags:   info.Flags,
	}, info.Spec, nil
}

// DecodeFixedHeaderFor parses a GPQC fixed header and verifies it matches expectedKind and expectedSuite.
func DecodeFixedHeaderFor(b []byte, expectedKind pqc.Kind, expectedSuite pqc.SuiteID) (FixedHeader, pqc.SuiteSpec, error) {
	h, spec, err := DecodeFixedHeader(b)
	if err != nil {
		return FixedHeader{}, pqc.SuiteSpec{}, err
	}
	if code := validateFixedHeaderMatch(uint8(h.Kind), uint8(expectedKind), uint16(h.SuiteID), uint16(expectedSuite)); code != wireErrOK {
		return FixedHeader{}, pqc.SuiteSpec{}, wireErrorFromCode(code)
	}
	return h, spec, nil
}

// ValidateSingleHeader parses a single-shot GPQC header and enforces expectedSuite and SingleKind.
func ValidateSingleHeader(b []byte, expectedSuite pqc.SuiteID) (FixedHeader, pqc.SuiteSpec, error) {
	spec, ok := pqc.LookupSuiteSpec(expectedSuite)
	if !ok {
		return FixedHeader{}, pqc.SuiteSpec{}, pqc.ErrUnsupportedSuite
	}
	return DecodeFixedHeaderFor(b, spec.SingleKind, expectedSuite)
}

// KeyHeader is the 8-byte prefix of a serialized GPQK box key.
type KeyHeader struct {
	Version uint8
	KeyKind pqc.KeyKind
	SuiteID pqc.SuiteID
}

// EncodeKeyHeader writes kh into an 8-byte array.
func EncodeKeyHeader(kh KeyHeader) [KeyHeaderSize]byte {
	return encodeKeyHeaderBytes(kh.Version, uint8(kh.KeyKind), uint16(kh.SuiteID))
}

// DecodeKeyHeader validates a GPQK key header and returns a subslice of b containing the raw key bytes.
func DecodeKeyHeader(b []byte, expectedKind pqc.KeyKind, expectedSuite pqc.SuiteID) ([]byte, error) {
	off, code := validateKeyHeaderCore(b, pqc.WireVersion, uint8(expectedKind), uint16(expectedSuite))
	if code != wireErrOK {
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

// StreamHeaderResult holds parsed fields of a validated STREAM header.
// EncOrSalt aliases the input slice passed to ValidateStreamHeader.
type StreamHeaderResult struct {
	Header    FixedHeader
	Spec      pqc.SuiteSpec
	EncOrSalt []byte
	ChunkSize uint32
	TotalLen  int
}

// ValidateStreamHeader validates a StreamHeader [FixedHeader(9B) | EncOrSalt | ChunkSize(4B BE)].
// The returned EncOrSalt slice aliases b; callers must copy it if b is mutated later.
func ValidateStreamHeader(b []byte) (StreamHeaderResult, error) {
	h, spec, err := DecodeFixedHeader(b)
	if err != nil {
		return StreamHeaderResult{}, err
	}
	encStart, encEnd, totalLen, chunkSize, code := validateStreamHeaderBounds(b, streamHeaderParams{
		hdrKind:        uint8(h.Kind),
		specStreamKind: uint8(spec.StreamKind),
		isAuthStream:   h.Kind == pqc.KindAuthStream,
		encOrSaltSize:  spec.EncOrSaltSize,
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
