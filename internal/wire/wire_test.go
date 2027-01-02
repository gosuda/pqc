package wire

import (
	"bytes"
	"encoding/binary"
	"errors"
	"testing"

	"gosuda.org/pqc"
)

func TestStartHeaderRoundTripAndModes(t *testing.T) {
	h := StartHeader{
		Version: pqc.WireVersion,
		Mode:    pqc.ModeSingle,
		SuiteID: pqc.SuiteSealBoxX448MLKEM1024HQC5,
	}
	enc := EncodeStartHeader(h)
	got, spec, err := ValidateSingleHeader(enc[:], h.SuiteID)
	if err != nil || got != h || spec.ID != h.SuiteID {
		t.Fatalf("ValidateSingleHeader failed: (%+v, %+v, %v)", got, spec, err)
	}
	if _, _, err := ValidateSingleHeader(enc[:], pqc.SuiteSealBoxX448MLKEM1024AEGIS256); !errors.Is(err, pqc.ErrSuiteMismatch) {
		t.Fatalf("wrong suite: got %v, want ErrSuiteMismatch", err)
	}

	// Valid AuthBox stream with ephemeral delegation mode.
	authH := StartHeader{
		Version: pqc.WireVersion,
		Mode:    pqc.ModeStreamDelegate,
		SuiteID: pqc.SuiteAuthBoxMLDSA87Ed448X448MLKEM1024,
	}
	authEnc := EncodeStartHeader(authH)
	if _, _, err := DecodeStartHeaderFor(authEnc[:], pqc.ModeStreamDelegate, authH.SuiteID); err != nil {
		t.Fatalf("valid authstream with delegate failed: %v", err)
	}
	if _, _, err := DecodeStartHeaderForModes(authEnc[:], authH.SuiteID, pqc.ModeStream, pqc.ModeStreamDelegate); err != nil {
		t.Fatalf("DecodeStartHeaderForModes valid failed: %v", err)
	}
	if _, _, err := DecodeStartHeaderFor(authEnc[:], pqc.ModeStream, authH.SuiteID); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("mismatched mode: got %v, want ErrOpenFailed", err)
	}
}

func TestStartHeaderRejections(t *testing.T) {
	cases := []struct {
		name string
		raw  []byte
		want error
	}{
		{"empty", nil, pqc.ErrOpenFailed},
		{"short-1B", []byte{0x30}, pqc.ErrOpenFailed},
		{"bad-version-v1", []byte{0x10, 0x31}, pqc.ErrUnsupportedSuite},
		{"suite-zero", []byte{0x30, 0x00}, pqc.ErrUnsupportedSuite},
		{"suite-reserved-F0", []byte{0x30, 0xF0}, pqc.ErrUnsupportedSuite},
		{"suite-unknown", []byte{0x30, 0x7F}, pqc.ErrUnsupportedSuite},
		{"det-stream", []byte{(pqc.WireVersion << 4) | uint8(pqc.ModeStream), 0x1A}, pqc.ErrOpenFailed},
		{"secretbox-bad-mode", []byte{(pqc.WireVersion << 4) | 0x02, 0x11}, pqc.ErrOpenFailed},
		{"sealbox-bad-mode", []byte{(pqc.WireVersion << 4) | 0x04, 0x31}, pqc.ErrOpenFailed},
		{"authbox-bad-mode", []byte{(pqc.WireVersion << 4) | 0x03, 0x41}, pqc.ErrOpenFailed},
		{"cascade-bad-mode", []byte{(pqc.WireVersion << 4) | 0x02, 0x21}, pqc.ErrOpenFailed},
	}
	for _, tc := range cases {
		if _, _, err := DecodeStartHeader(tc.raw); !errors.Is(err, tc.want) {
			t.Fatalf("%s: got %v, want %v", tc.name, err, tc.want)
		}
	}
}

func TestKeyHeaderValidation(t *testing.T) {
	kh := KeyHeader{
		Version: pqc.WireVersion,
		KeyKind: pqc.KeyKindCascadeStaticPK,
		SuiteID: pqc.SuiteCascadeDecaf448MLKEM1024AEGIS256,
	}
	raw := EncodeKeyHeader(kh)
	payload := []byte{0xDE, 0xAD, 0xBE, 0xEF}
	full := append(raw[:], payload...)

	got, err := DecodeKeyHeader(full, kh.KeyKind, kh.SuiteID)
	if err != nil || !bytes.Equal(got, payload) {
		t.Fatalf("DecodeKeyHeader failed: (%x, %v)", got, err)
	}
	if _, err := DecodeKeyHeader(full[:1], kh.KeyKind, kh.SuiteID); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("short key header: %v", err)
	}
	badVer := []byte{0x18, uint8(kh.SuiteID)}
	if _, err := DecodeKeyHeader(badVer, kh.KeyKind, kh.SuiteID); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("bad key version: %v", err)
	}
	badReserved := []byte{(pqc.WireVersion << 4) | uint8(kh.KeyKind), 0xF0}
	if _, err := DecodeKeyHeader(badReserved, kh.KeyKind, kh.SuiteID); !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("reserved suite byte: %v", err)
	}
	unregistered := []byte{(pqc.WireVersion << 4) | uint8(kh.KeyKind), 0x7F}
	if _, err := DecodeKeyHeader(unregistered, kh.KeyKind, kh.SuiteID); !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("unregistered suite byte: got %v, want ErrUnsupportedSuite", err)
	}
	if _, err := DecodeKeyHeader(full, pqc.KeyKindSealPK, kh.SuiteID); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("wrong key kind: %v", err)
	}
	if _, err := DecodeKeyHeader(full, kh.KeyKind, pqc.SuiteCascadeP521MLKEM1024AES256GCM); !errors.Is(err, pqc.ErrSuiteMismatch) {
		t.Fatalf("wrong suite: %v", err)
	}
}

func TestLPHelpers(t *testing.T) {
	lp16, err := AppendLP16(nil, []byte("abc"))
	if err != nil || !bytes.Equal(lp16, []byte{0x00, 0x03, 'a', 'b', 'c'}) {
		t.Fatalf("AppendLP16 failed: (%x, %v)", lp16, err)
	}
	if _, err := AppendLP16(nil, make([]byte, 65536)); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("AppendLP16 oversized: got %v, want ErrInvalidInput", err)
	}
	lp64 := AppendLP64(nil, []byte("xy"))
	if !bytes.Equal(lp64, []byte{0, 0, 0, 0, 0, 0, 0, 2, 'x', 'y'}) {
		t.Fatalf("AppendLP64 = %x", lp64)
	}
}

func TestDecodeU16BE(t *testing.T) {
	for _, short := range [][]byte{nil, {}, {0xAB}} {
		if v, ok := DecodeU16BE(short); ok || v != 0 {
			t.Fatalf("DecodeU16BE(%x) = (%#x, %v), want (0, false)", short, v, ok)
		}
	}
	cases := []struct {
		in   []byte
		want uint16
	}{
		{[]byte{0x00, 0x00}, 0x0000},
		{[]byte{0x00, 0xFF}, 0x00FF},
		{[]byte{0x01, 0x00}, 0x0100},
		{[]byte{0x12, 0x34, 0x56}, 0x1234},
		{[]byte{0xFF, 0xFF}, 0xFFFF},
	}
	for _, tc := range cases {
		got, ok := DecodeU16BE(tc.in)
		if !ok || got != tc.want {
			t.Fatalf("DecodeU16BE(%x) = (%#x, %v), want (%#x, true)", tc.in, got, ok, tc.want)
		}
	}
}

type streamHdrInput struct {
	mode      pqc.Mode
	suite     pqc.SuiteID
	encLen    int
	chunkSize uint32
}

func buildStreamHeader(in streamHdrInput) []byte {
	sh := EncodeStartHeader(StartHeader{Version: pqc.WireVersion, Mode: in.mode, SuiteID: in.suite})
	enc := make([]byte, in.encLen)
	if in.encLen > 0 {
		enc[0] = 0x42
	}
	var cs [4]byte
	binary.BigEndian.PutUint32(cs[:], in.chunkSize)
	out := append([]byte(nil), sh[:]...)
	out = append(out, enc...)
	return append(out, cs[:]...)
}

func TestStreamHeaderValidAndTruncated(t *testing.T) {
	hdr := buildStreamHeader(streamHdrInput{pqc.ModeStream, pqc.SuiteSecretBoxAEGIS256CMT, 32, 65536})
	res, err := ValidateStreamHeader(hdr)
	if err != nil || res.ChunkSize != 65536 || res.TotalLen != 38 || res.EncOrSalt[0] != 0x42 {
		t.Fatalf("ValidateStreamHeader valid failed: (%+v, %v)", res, err)
	}
	if _, err := ValidateStreamHeaderFor(hdr, pqc.ModeStream, pqc.SuiteSecretBoxAEGIS256CMT); err != nil {
		t.Fatalf("ValidateStreamHeaderFor valid failed: %v", err)
	}
	if _, err := ValidateStreamHeader(hdr[:len(hdr)-1]); !errors.Is(err, pqc.ErrTruncatedStream) {
		t.Fatalf("truncated stream: got %v, want ErrTruncatedStream", err)
	}
	// Single-shot mode headers must be rejected with ErrOpenFailed by ValidateStreamHeader.
	singleOnly := buildStreamHeader(streamHdrInput{pqc.ModeSingle, pqc.SuiteSecretBoxAES256GCMSIVDetCTX, 0, 4096})
	if _, err := ValidateStreamHeader(singleOnly); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("single-only suite: got %v, want ErrOpenFailed", err)
	}
	singleMode := buildStreamHeader(streamHdrInput{pqc.ModeSingle, pqc.SuiteSecretBoxAEGIS256CMT, 32, 65536})
	if _, err := ValidateStreamHeader(singleMode); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("single-shot header: got %v, want ErrOpenFailed", err)
	}
}

func TestStreamHeaderSealBoxPSK(t *testing.T) {
	pskStream := buildStreamHeader(streamHdrInput{pqc.ModeStreamPSK, pqc.SuiteSealBoxX448MLKEM1024AEGIS256, 1656, 4096})
	if _, err := ValidateStreamHeaderFor(pskStream, pqc.ModeStreamPSK, pqc.SuiteSealBoxX448MLKEM1024AEGIS256); err != nil {
		t.Fatalf("sealbox ModeStreamPSK failed: %v", err)
	}
	if _, err := ValidateStreamHeaderFor(pskStream, pqc.ModeStream, pqc.SuiteSealBoxX448MLKEM1024AEGIS256); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("sealbox wrong expectedMode: got %v, want ErrOpenFailed", err)
	}
}

func TestStreamHeaderChunkBounds(t *testing.T) {
	badCases := []struct {
		name string
		in   streamHdrInput
	}{
		{"secret-lt-1k", streamHdrInput{pqc.ModeStream, pqc.SuiteSecretBoxAEGIS256CMT, 32, 1023}},
		{"secret-gt-1m", streamHdrInput{pqc.ModeStream, pqc.SuiteSecretBoxAEGIS256CMT, 32, MaxChunkSize + 1}},
		{"auth-lt-64k", streamHdrInput{pqc.ModeStreamDelegate, pqc.SuiteAuthBoxMLDSA87Ed448X448MLKEM1024, 1656, 4096}},
		{"auth-nondeleg-lt-64k", streamHdrInput{pqc.ModeStream, pqc.SuiteAuthBoxMLDSA87P521MLKEM1024, 1749, 4096}},
	}
	for _, tc := range badCases {
		if _, err := ValidateStreamHeader(buildStreamHeader(tc.in)); !errors.Is(err, pqc.ErrOpenFailed) {
			t.Fatalf("%s: got %v, want ErrOpenFailed", tc.name, err)
		}
	}
	authOK := buildStreamHeader(streamHdrInput{pqc.ModeStreamDelegate, pqc.SuiteAuthBoxMLDSA87Ed448X448MLKEM1024, 1656, 65536})
	if _, err := ValidateStreamHeader(authOK); err != nil {
		t.Fatalf("authstream chunk 64KiB failed: %v", err)
	}
}
