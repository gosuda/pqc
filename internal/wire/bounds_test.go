package wire

import (
	"encoding/binary"
	"math"
	"testing"

	"gosuda.org/pqc"
)

func TestDecodeOffsets(t *testing.T) {
	b := []byte{0xff, 0, 0x81, 0xa5, 0x7f}
	for _, off := range []int{math.MinInt, -1, 0, 1, 2, 3, 4, 5, math.MaxInt - 1, math.MaxInt} {
		check16(t, b, off)
		check32(t, b, off)
	}
}

func check16(t *testing.T, b []byte, off int) {
	t.Helper()
	a, ok := decodeU16BE(b, off)
	if off < 0 || off > len(b)-2 {
		if ok || a != 0 {
			t.Fatalf("u16 at invalid offset %d", off)
		}
	} else if !ok || a != binary.BigEndian.Uint16(b[off:]) {
		t.Fatalf("u16 at %d", off)
	}
}

func check32(t *testing.T, b []byte, off int) {
	t.Helper()
	v, ok := decodeU32BE(b, off)
	if off < 0 || off > len(b)-4 {
		if ok || v != 0 {
			t.Fatalf("u32 at invalid offset %d", off)
		}
	} else if !ok || v != binary.BigEndian.Uint32(b[off:]) {
		t.Fatalf("u32 at %d", off)
	}
}

func TestStreamHeaderSliceOwnership(t *testing.T) {
	for _, in := range []streamHdrInput{
		{pqc.ModeStream, pqc.SuiteSecretBoxAEGIS256CMT, 32, 1024},
		{pqc.ModeStreamPSK, pqc.SuiteSealBoxX448MLKEM1024AEGIS256, 1656, MaxChunkSize},
		{pqc.ModeStreamDelegate, pqc.SuiteAuthBoxMLDSA87Ed448X448MLKEM1024, 1656, 65536},
	} {
		b := buildStreamHeader(in)
		h, err := ValidateStreamHeaderFor(b, in.mode, in.suite)
		if err != nil || len(h.EncOrSalt) != in.encLen || &h.EncOrSalt[0] != &b[StartHeaderSize] || h.TotalLen != len(b) || h.ChunkSize != in.chunkSize {
			t.Fatalf("incorrect view of suite %x: %v", in.suite, err)
		}
	}
}

func TestStreamBoundsErrors(t *testing.T) {
	p := streamHeaderParams{family: uint8(pqc.FamilySecretBox), hdrMode: uint8(pqc.ModeStream), modeSupported: true, encOrSaltSize: 32}
	for _, tc := range []struct {
		size      int
		mode      pqc.Mode
		supported bool
		want      uint8
	}{
		{math.MinInt, pqc.ModeStream, true, wireErrUnsupportedSuite},
		{math.MaxInt, pqc.ModeSingle, true, wireErrUnsupportedSuite},
		{MaxChunkSize + 1, pqc.ModeStream, true, wireErrUnsupportedSuite},
		{32, pqc.ModeSingle, false, wireErrUnsupportedSuite},
		{32, pqc.ModeSingle, true, wireErrOpenFailed},
		{MaxChunkSize, pqc.ModeStream, true, wireErrTruncatedStream},
		{0, pqc.ModeStream, true, wireErrTruncatedStream},
	} {
		p.encOrSaltSize, p.hdrMode, p.modeSupported = tc.size, uint8(tc.mode), tc.supported
		a, b, n, c, code := validateStreamHeaderBounds(nil, p)
		if code != tc.want || a != 0 || b != 0 || n != 0 || c != 0 {
			t.Fatalf("params %+v: %d,%d,%d,%d,%d", p, a, b, n, c, code)
		}
	}
}
