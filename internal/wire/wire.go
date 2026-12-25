package wire

import (
	"encoding/binary"
	"math"

	"gosuda.org/pqc"
)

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
)

var (
	magicPacket = [4]byte{'G', 'P', 'Q', 'C'}
	magicKey    = [4]byte{'G', 'P', 'Q', 'K'}
)

// FixedHeader is the 9-byte prefix bound into HPKE info and AEAD AAD.
type FixedHeader struct {
	Version uint8
	Kind    pqc.Kind
	SuiteID pqc.SuiteID
	Flags   pqc.Flags
}

// EncodeFixedHeader writes h into a 9-byte array.
func EncodeFixedHeader(h FixedHeader) [FixedHeaderSize]byte {
	var out [FixedHeaderSize]byte
	out[0] = magicPacket[0]
	out[1] = magicPacket[1]
	out[2] = magicPacket[2]
	out[3] = magicPacket[3]
	out[4] = h.Version
	out[5] = uint8(h.Kind)
	binary.BigEndian.PutUint16(out[6:8], uint16(h.SuiteID))
	out[8] = uint8(h.Flags)
	return out
}

// DecodeFixedHeader parses and validates the 9-byte GPQC fixed header prefix of b.
func DecodeFixedHeader(b []byte) (FixedHeader, pqc.SuiteSpec, error) {
	if len(b) < FixedHeaderSize || !hasMagic(b, magicPacket) {
		return FixedHeader{}, pqc.SuiteSpec{}, pqc.ErrOpenFailed
	}
	if b[4] != pqc.WireVersion {
		return FixedHeader{}, pqc.SuiteSpec{}, pqc.ErrUnsupportedSuite
	}
	h := FixedHeader{
		Version: b[4],
		Kind:    pqc.Kind(b[5]),
		SuiteID: pqc.SuiteID(binary.BigEndian.Uint16(b[6:8])),
		Flags:   pqc.Flags(b[8]),
	}
	spec, ok := pqc.LookupSuiteSpec(h.SuiteID)
	if !ok || !spec.SupportsKind(h.Kind) {
		return FixedHeader{}, pqc.SuiteSpec{}, pqc.ErrUnsupportedSuite
	}
	if err := validateHeaderFlags(h, spec); err != nil {
		return FixedHeader{}, pqc.SuiteSpec{}, err
	}
	return h, spec, nil
}

// DecodeFixedHeaderFor parses a GPQC fixed header and verifies it matches expectedKind and expectedSuite.
func DecodeFixedHeaderFor(b []byte, expectedKind pqc.Kind, expectedSuite pqc.SuiteID) (FixedHeader, pqc.SuiteSpec, error) {
	h, spec, err := DecodeFixedHeader(b)
	if err != nil {
		return FixedHeader{}, pqc.SuiteSpec{}, err
	}
	if h.SuiteID != expectedSuite {
		return FixedHeader{}, pqc.SuiteSpec{}, pqc.ErrSuiteMismatch
	}
	if h.Kind != expectedKind {
		return FixedHeader{}, pqc.SuiteSpec{}, pqc.ErrOpenFailed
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

func validateHeaderFlags(h FixedHeader, spec pqc.SuiteSpec) error {
	if h.Flags&pqc.FlagReservedMask != 0 {
		return pqc.ErrOpenFailed
	}
	if (h.Flags & spec.RequiredFlags) != spec.RequiredFlags {
		return pqc.ErrOpenFailed
	}
	allowed := spec.RequiredFlags
	if h.Kind == pqc.KindAuthStream {
		allowed |= pqc.FlagEphemeralDelegate
	}
	if h.Flags&^allowed != 0 {
		return pqc.ErrOpenFailed
	}
	return nil
}

func hasMagic(b []byte, magic [4]byte) bool {
	return b[0] == magic[0] && b[1] == magic[1] && b[2] == magic[2] && b[3] == magic[3]
}

// KeyHeader is the 8-byte prefix of a serialized GPQK box key.
type KeyHeader struct {
	Version uint8
	KeyKind pqc.KeyKind
	SuiteID pqc.SuiteID
}

// EncodeKeyHeader writes kh into an 8-byte array.
func EncodeKeyHeader(kh KeyHeader) [KeyHeaderSize]byte {
	var out [KeyHeaderSize]byte
	out[0] = magicKey[0]
	out[1] = magicKey[1]
	out[2] = magicKey[2]
	out[3] = magicKey[3]
	out[4] = kh.Version
	out[5] = uint8(kh.KeyKind)
	binary.BigEndian.PutUint16(out[6:8], uint16(kh.SuiteID))
	return out
}

// DecodeKeyHeader validates a GPQK key header and returns a subslice of b containing the raw key bytes.
func DecodeKeyHeader(b []byte, expectedKind pqc.KeyKind, expectedSuite pqc.SuiteID) ([]byte, error) {
	if len(b) < KeyHeaderSize || !hasMagic(b, magicKey) || b[4] != pqc.WireVersion {
		return nil, pqc.ErrInvalidKey
	}
	if pqc.KeyKind(b[5]) != expectedKind {
		return nil, pqc.ErrInvalidKey
	}
	gotSuite := pqc.SuiteID(binary.BigEndian.Uint16(b[6:8]))
	if gotSuite != expectedSuite {
		return nil, pqc.ErrSuiteMismatch
	}
	return b[KeyHeaderSize:], nil
}

// AppendLP16 appends uint16_be(len(data)) || data to dst.
func AppendLP16(dst, data []byte) ([]byte, error) {
	n := len(data)
	if n > math.MaxUint16 {
		return nil, pqc.ErrInvalidInput
	}
	var lenBuf [2]byte
	binary.BigEndian.PutUint16(lenBuf[:], uint16(n))
	dst = append(dst, lenBuf[:]...)
	return append(dst, data...), nil
}

// AppendLP64 appends uint64_be(len(data)) || data to dst.
func AppendLP64(dst, data []byte) []byte {
	var lenBuf [8]byte
	binary.BigEndian.PutUint64(lenBuf[:], uint64(len(data)))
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
	if spec.StreamKind == 0 || h.Kind != spec.StreamKind {
		return StreamHeaderResult{}, pqc.ErrUnsupportedSuite
	}
	totalLen := FixedHeaderSize + spec.EncOrSaltSize + 4
	if len(b) < totalLen {
		return StreamHeaderResult{}, pqc.ErrTruncatedStream
	}
	encEnd := FixedHeaderSize + spec.EncOrSaltSize
	chunkSize := binary.BigEndian.Uint32(b[encEnd:totalLen])
	minChunk := uint32(MinChunkSize)
	if h.Kind == pqc.KindAuthStream {
		minChunk = MinAuthStreamChunkSize
	}
	if chunkSize < minChunk || chunkSize > MaxChunkSize {
		return StreamHeaderResult{}, pqc.ErrOpenFailed
	}
	return StreamHeaderResult{
		Header:    h,
		Spec:      spec,
		EncOrSalt: b[FixedHeaderSize:encEnd],
		ChunkSize: chunkSize,
		TotalLen:  totalLen,
	}, nil
}
