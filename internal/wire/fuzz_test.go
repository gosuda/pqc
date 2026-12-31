package wire

import (
	"encoding/binary"
	"testing"

	"gosuda.org/pqc"
)

const maxFuzzInput = 65536

func buildStreamHeaderSeed(suiteID pqc.SuiteID, mode pqc.Mode, chunkSize uint32) []byte {
	spec, _ := pqc.LookupSuiteSpec(suiteID)
	sh := EncodeStartHeader(StartHeader{
		Version: pqc.WireVersion,
		Mode:    mode,
		SuiteID: suiteID,
	})
	buf := make([]byte, StartHeaderSize+spec.EncOrSaltSize+4)
	copy(buf[:StartHeaderSize], sh[:])
	binary.BigEndian.PutUint32(buf[StartHeaderSize+spec.EncOrSaltSize:], chunkSize)
	return buf
}

func seedWireCorpus(f *testing.F) {
	f.Helper()
	f.Add([]byte(nil))
	f.Add([]byte{})
	f.Add([]byte{0x30})
	f.Add([]byte{0x10, 0x01})
	f.Add([]byte{0x30, 0x00})
	f.Add([]byte{0x30, 0xF0})
	f.Add([]byte{0x31, 0x1A})
	f.Add(buildStreamHeaderSeed(pqc.SuiteSecretBoxAEGIS256CMT, pqc.ModeStream, 0xffffffff))
	f.Add(buildStreamHeaderSeed(pqc.SuiteSecretBoxAEGIS256CMT, pqc.ModeStream, 1))
	sh := EncodeStartHeader(StartHeader{
		Version: pqc.WireVersion,
		Mode:    pqc.ModeSingle,
		SuiteID: pqc.SuiteSealBoxX448MLKEM1024AEGIS256,
	})
	f.Add(sh[:])
	kh := EncodeKeyHeader(KeyHeader{
		Version: pqc.WireVersion,
		KeyKind: pqc.KeyKindSymKey,
		SuiteID: pqc.SuiteSecretBoxAEGIS256CMT,
	})
	f.Add(append(kh[:], make([]byte, 32)...))
	f.Add(buildStreamHeaderSeed(pqc.SuiteSecretBoxAEGIS256CMT, pqc.ModeStream, MinChunkSize))
	f.Add(buildStreamHeaderSeed(pqc.SuiteSealBoxX448MLKEM1024AEGIS256, pqc.ModeStreamPSK, MinChunkSize))
	f.Add(buildStreamHeaderSeed(pqc.SuiteAuthBoxMLDSA87Ed448X448MLKEM1024, pqc.ModeStreamDelegate, MinAuthStreamChunkSize))
}

func FuzzWireDecoders(f *testing.F) {
	seedWireCorpus(f)
	f.Fuzz(func(t *testing.T, data []byte) {
		if len(data) > maxFuzzInput {
			return
		}
		_, _, _ = DecodeStartHeader(data)
		_, _, _ = DecodeStartHeaderFor(data, pqc.ModeSingle, pqc.SuiteSealBoxX448MLKEM1024AEGIS256)
		_, _, _ = DecodeStartHeaderForModes(data, pqc.SuiteAuthBoxMLDSA87Ed448X448MLKEM1024, pqc.ModeStream, pqc.ModeStreamDelegate)
		_, _, _ = ValidateSingleHeader(data, pqc.SuiteSealBoxX448MLKEM1024AEGIS256)
		_, _ = DecodeKeyHeader(data, pqc.KeyKindSealPK, pqc.SuiteSealBoxX448MLKEM1024AEGIS256)
		_, _ = DecodeKeyHeader(data, pqc.KeyKindSymKey, pqc.SuiteSecretBoxAEGIS256CMT)
		_, _ = ValidateStreamHeader(data)
		_, _ = ValidateStreamHeaderFor(data, pqc.ModeStreamPSK, pqc.SuiteSealBoxX448MLKEM1024AEGIS256)
	})
}
