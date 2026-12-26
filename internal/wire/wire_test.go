package wire

import (
	"bytes"
	"encoding/binary"
	"errors"
	"testing"

	"gosuda.org/pqc"
)

func TestFixedHeaderRoundTripAndFlags(t *testing.T) {
	h := FixedHeader{
		Version: pqc.WireVersion,
		Kind:    pqc.KindSealBox,
		SuiteID: pqc.SuiteSealBoxX448MLKEM1024HQC5,
		Flags:   pqc.FlagProvisionalSpec,
	}
	enc := EncodeFixedHeader(h)
	got, spec, err := ValidateSingleHeader(enc[:], h.SuiteID)
	if err != nil || got != h || spec.ID != h.SuiteID {
		t.Fatalf("ValidateSingleHeader failed: (%+v, %+v, %v)", got, spec, err)
	}
	if _, _, err := ValidateSingleHeader(enc[:], pqc.SuiteSealBoxX448MLKEM1024AEGIS256); !errors.Is(err, pqc.ErrSuiteMismatch) {
		t.Fatalf("wrong suite: got %v, want ErrSuiteMismatch", err)
	}

	// Valid KindAuthStream + FlagEphemeralDelegate
	authH := FixedHeader{
		Version: pqc.WireVersion,
		Kind:    pqc.KindAuthStream,
		SuiteID: pqc.SuiteAuthBoxMLDSA87Ed448X448MLKEM1024,
		Flags:   pqc.FlagEphemeralDelegate,
	}
	authEnc := EncodeFixedHeader(authH)
	if _, _, err := DecodeFixedHeaderFor(authEnc[:], pqc.KindAuthStream, authH.SuiteID); err != nil {
		t.Fatalf("valid authstream with delegate failed: %v", err)
	}
}

func TestFixedHeaderRejections(t *testing.T) {
	prov := EncodeFixedHeader(FixedHeader{
		Version: pqc.WireVersion,
		Kind:    pqc.KindSealBox,
		SuiteID: pqc.SuiteSealBoxX448MLKEM1024HQC5,
		Flags:   pqc.FlagProvisionalSpec,
	})
	nonProv := EncodeFixedHeader(FixedHeader{
		Version: pqc.WireVersion,
		Kind:    pqc.KindSealBox,
		SuiteID: pqc.SuiteSealBoxX448MLKEM1024AEGIS256,
		Flags:   pqc.FlagNone,
	})

	cases := []struct {
		name string
		raw  []byte
		want error
	}{
		{"short", prov[:5], pqc.ErrOpenFailed},
		{"bad-magic", []byte{'X', 'P', 'Q', 'C', 1, 3, 0x01, 0x11, 0}, pqc.ErrOpenFailed},
		{"bad-version", []byte{'G', 'P', 'Q', 'C', 2, 3, 0x01, 0x11, 0}, pqc.ErrUnsupportedSuite},
		{"missing-provisional", []byte{prov[0], prov[1], prov[2], prov[3], prov[4], prov[5], prov[6], prov[7], 0x00}, pqc.ErrOpenFailed},
		{"unexpected-provisional", []byte{nonProv[0], nonProv[1], nonProv[2], nonProv[3], nonProv[4], nonProv[5], nonProv[6], nonProv[7], uint8(pqc.FlagProvisionalSpec)}, pqc.ErrOpenFailed},
		{"reserved-flag", []byte{prov[0], prov[1], prov[2], prov[3], prov[4], prov[5], prov[6], prov[7], uint8(pqc.FlagProvisionalSpec | 0x04)}, pqc.ErrOpenFailed},
		{"delegate-on-sealbox", []byte{nonProv[0], nonProv[1], nonProv[2], nonProv[3], nonProv[4], nonProv[5], nonProv[6], nonProv[7], uint8(pqc.FlagEphemeralDelegate)}, pqc.ErrOpenFailed},
		{"bad-suite-kind-pair", []byte{'G', 'P', 'Q', 'C', 1, uint8(pqc.KindSecretBox), 0x01, 0x11, 0}, pqc.ErrUnsupportedSuite},
	}
	for _, tc := range cases {
		if _, _, err := DecodeFixedHeader(tc.raw); !errors.Is(err, tc.want) {
			t.Fatalf("%s: got %v, want %v", tc.name, err, tc.want)
		}
	}
}

func TestKeyHeaderValidation(t *testing.T) {
	kh := KeyHeader{
		Version: pqc.WireVersion,
		KeyKind: pqc.KeyKindAuthPSKRecipPK,
		SuiteID: pqc.SuiteAuthBoxPSKX448MLKEM1024AEGIS256,
	}
	raw := EncodeKeyHeader(kh)
	payload := []byte{0xDE, 0xAD, 0xBE, 0xEF}
	full := append(raw[:], payload...)

	got, err := DecodeKeyHeader(full, pqc.KeyKindAuthPSKRecipPK, pqc.SuiteAuthBoxPSKX448MLKEM1024AEGIS256)
	if err != nil || !bytes.Equal(got, payload) {
		t.Fatalf("DecodeKeyHeader failed: (%x, %v)", got, err)
	}
	if _, err := DecodeKeyHeader(full[:4], kh.KeyKind, kh.SuiteID); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("short key header: %v", err)
	}
	badMagic := append([]byte(nil), full...)
	badMagic[0] = 'X'
	if _, err := DecodeKeyHeader(badMagic, kh.KeyKind, kh.SuiteID); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("bad key magic: %v", err)
	}
	badVer := append([]byte(nil), full...)
	badVer[4] = 0x02
	if _, err := DecodeKeyHeader(badVer, kh.KeyKind, kh.SuiteID); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("bad key version: %v", err)
	}
	if _, err := DecodeKeyHeader(full, pqc.KeyKindSealPK, kh.SuiteID); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("wrong key kind: %v", err)
	}
	if _, err := DecodeKeyHeader(full, kh.KeyKind, pqc.SuiteSealBoxX448MLKEM1024AEGIS256); !errors.Is(err, pqc.ErrSuiteMismatch) {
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

type streamHdrInput struct {
	kind      pqc.Kind
	suite     pqc.SuiteID
	flags     pqc.Flags
	encLen    int
	chunkSize uint32
}

func buildStreamHeader(in streamHdrInput) []byte {
	fh := EncodeFixedHeader(FixedHeader{Version: pqc.WireVersion, Kind: in.kind, SuiteID: in.suite, Flags: in.flags})
	enc := make([]byte, in.encLen)
	if in.encLen > 0 {
		enc[0] = 0x42
	}
	var cs [4]byte
	binary.BigEndian.PutUint32(cs[:], in.chunkSize)
	out := append([]byte(nil), fh[:]...)
	out = append(out, enc...)
	return append(out, cs[:]...)
}

func TestStreamHeaderValidAndTruncated(t *testing.T) {
	hdr := buildStreamHeader(streamHdrInput{pqc.KindSecretStream, pqc.SuiteSecretBoxAEGIS256CMT, pqc.FlagNone, 32, 65536})
	res, err := ValidateStreamHeader(hdr)
	if err != nil || res.ChunkSize != 65536 || res.TotalLen != 45 || res.EncOrSalt[0] != 0x42 {
		t.Fatalf("ValidateStreamHeader valid failed: (%+v, %v)", res, err)
	}
	if _, err := ValidateStreamHeader(hdr[:len(hdr)-1]); !errors.Is(err, pqc.ErrTruncatedStream) {
		t.Fatalf("truncated stream: got %v, want ErrTruncatedStream", err)
	}
	singleOnly := buildStreamHeader(streamHdrInput{pqc.KindSecretBox, pqc.SuiteSecretBoxAES256GCMSIVDetCTX, pqc.FlagNone, 0, 4096})
	if _, err := ValidateStreamHeader(singleOnly); !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("single-only suite: got %v, want ErrUnsupportedSuite", err)
	}
}

func TestStreamHeaderChunkBounds(t *testing.T) {
	badCases := []struct {
		name string
		in   streamHdrInput
	}{
		{"secret-lt-1k", streamHdrInput{pqc.KindSecretStream, pqc.SuiteSecretBoxAEGIS256CMT, pqc.FlagNone, 32, 1023}},
		{"secret-gt-1m", streamHdrInput{pqc.KindSecretStream, pqc.SuiteSecretBoxAEGIS256CMT, pqc.FlagNone, 32, MaxChunkSize + 1}},
		{"auth-lt-64k", streamHdrInput{pqc.KindAuthStream, pqc.SuiteAuthBoxMLDSA87Ed448X448MLKEM1024, pqc.FlagEphemeralDelegate, 1656, 4096}},
	}
	for _, tc := range badCases {
		if _, err := ValidateStreamHeader(buildStreamHeader(tc.in)); !errors.Is(err, pqc.ErrOpenFailed) {
			t.Fatalf("%s: got %v, want ErrOpenFailed", tc.name, err)
		}
	}
	authOK := buildStreamHeader(streamHdrInput{pqc.KindAuthStream, pqc.SuiteAuthBoxMLDSA87Ed448X448MLKEM1024, pqc.FlagEphemeralDelegate, 1656, 65536})
	if _, err := ValidateStreamHeader(authOK); err != nil {
		t.Fatalf("authstream chunk 64KiB failed: %v", err)
	}
}
