package wire

import (
	"encoding/binary"
	"testing"

	"gosuda.org/pqc"
)

const maxFuzzInput = 65536

func buildStreamHeaderSeed(suiteID pqc.SuiteID, chunkSize uint32) []byte {
	spec, _ := pqc.LookupSuiteSpec(suiteID)
	fh := EncodeFixedHeader(FixedHeader{
		Version: pqc.WireVersion,
		Kind:    spec.StreamKind,
		SuiteID: suiteID,
		Flags:   spec.RequiredFlags,
	})
	buf := make([]byte, FixedHeaderSize+spec.EncOrSaltSize+4)
	copy(buf[:FixedHeaderSize], fh[:])
	binary.BigEndian.PutUint32(buf[FixedHeaderSize+spec.EncOrSaltSize:], chunkSize)
	return buf
}

func seedWireCorpus(f *testing.F) {
	f.Helper()
	f.Add([]byte(nil))
	f.Add([]byte{})
	// Truncated GPQC fixed header.
	f.Add([]byte("GPQC\x01"))
	// Invalid magic and unknown suite ID.
	f.Add([]byte("XXXX\x01\x03\xff\xff\x00"))
	// Valid GPQC fixed header with unknown suite ID.
	f.Add([]byte("GPQC\x01\x03\xff\xff\x00"))
	// Oversized stream chunkSize (0xffffffff).
	f.Add(buildStreamHeaderSeed(pqc.SuiteSecretBoxAEGIS256CMT, 0xffffffff))
	// Undersized stream chunkSize (1 byte).
	f.Add(buildStreamHeaderSeed(pqc.SuiteSecretBoxAEGIS256CMT, 1))
	// Valid single-shot fixed header.
	fh := EncodeFixedHeader(FixedHeader{
		Version: pqc.WireVersion,
		Kind:    pqc.KindSealBox,
		SuiteID: pqc.SuiteSealBoxX448MLKEM1024AEGIS256,
		Flags:   pqc.FlagNone,
	})
	f.Add(fh[:])
	// Valid GPQK key header with 32-byte payload.
	kh := EncodeKeyHeader(KeyHeader{
		Version: pqc.WireVersion,
		KeyKind: pqc.KeyKindSymKey,
		SuiteID: pqc.SuiteSecretBoxAEGIS256CMT,
	})
	f.Add(append(kh[:], make([]byte, 32)...))
	// Valid STREAM header.
	f.Add(buildStreamHeaderSeed(pqc.SuiteSecretBoxAEGIS256CMT, MinChunkSize))
}

func FuzzWireDecoders(f *testing.F) {
	seedWireCorpus(f)
	f.Fuzz(func(t *testing.T, data []byte) {
		if len(data) > maxFuzzInput {
			return
		}
		_, _, _ = DecodeFixedHeader(data)
		_, _, _ = DecodeFixedHeaderFor(data, pqc.KindSealBox, pqc.SuiteSealBoxX448MLKEM1024AEGIS256)
		_, _, _ = ValidateSingleHeader(data, pqc.SuiteSealBoxX448MLKEM1024AEGIS256)
		_, _ = DecodeKeyHeader(data, pqc.KeyKindSealPK, pqc.SuiteSealBoxX448MLKEM1024AEGIS256)
		_, _ = DecodeKeyHeader(data, pqc.KeyKindSymKey, pqc.SuiteSecretBoxAEGIS256CMT)
		_, _ = ValidateStreamHeader(data)
	})
}
