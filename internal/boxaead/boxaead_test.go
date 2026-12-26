package boxaead

import (
	"bytes"
	"errors"
	"io"
	"testing"

	"gosuda.org/pqc"
)

func TestSingleShotAllAEADs(t *testing.T) {
	aeads := []pqc.AEADID{
		pqc.AEADAEGIS256CMT,
		pqc.AEADXChaCha20Poly1305CTX,
		pqc.AEADAES256GCMCTX,
		pqc.AEADAES256GCMSIVCTX,
		pqc.AEADAES256GCMSIVDetCTX,
	}
	for _, id := range aeads {
		verifySingleAEAD(t, id)
	}
}

func verifySingleAEAD(t *testing.T, id pqc.AEADID) {
	t.Helper()
	var key [32]byte
	for i := range key {
		key[i] = byte(i + 1)
	}
	nn, err := NonceSize(id)
	if err != nil {
		t.Fatalf("NonceSize(%x): %v", id, err)
	}
	nonce := make([]byte, nn)
	for i := range nonce {
		nonce[i] = byte(0xA0 + i)
	}
	msg := []byte("hello post-quantum world")
	aad := []byte("associated data")
	op := Op{AEADID: id, Key: &key, Nonce: nonce, AAD: aad}

	ct, err := SealSingle(op, nil, msg)
	if err != nil {
		t.Fatalf("SealSingle(%x): %v", id, err)
	}
	pt, err := OpenSingle(op, nil, ct)
	if err != nil || !bytes.Equal(pt, msg) {
		t.Fatalf("OpenSingle(%x): %v", id, err)
	}
	badKey := key
	badKey[0] ^= 1
	badOp := Op{AEADID: id, Key: &badKey, Nonce: nonce, AAD: aad}
	if _, err := OpenSingle(badOp, nil, ct); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("wrong key err = %v, want ErrOpenFailed", err)
	}
	badCT := append([]byte(nil), ct...)
	badCT[len(badCT)-1] ^= 0x80
	if _, err := OpenSingle(op, nil, badCT); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("tampered tag err = %v, want ErrOpenFailed", err)
	}
}

func TestStreamStateRekeyEmptyAndErrors(t *testing.T) {
	for _, id := range []pqc.AEADID{
		pqc.AEADAEGIS256CMT,
		pqc.AEADXChaCha20Poly1305CTX,
		pqc.AEADAES256GCMCTX,
		pqc.AEADAES256GCMSIVCTX,
	} {
		verifyStreamAEAD(t, id)
	}
}

func verifyStreamAEAD(t *testing.T, id pqc.AEADID) {
	t.Helper()
	hdr := []byte("GPQC\x01\x02\x00\x01\x0001234567890123456789012345678901\x00\x00\x04\x00")
	key := make([]byte, 32)
	key[0] = 0x55
	cfg := StreamConfig{AEADID: id, StreamHeader: hdr, StreamKey: key, UserAAD: []byte("stream-aad"), MaxFramePayload: 1024}

	wireBytes := writeSampleStream(t, cfg)
	readSampleStream(t, cfg, wireBytes)
	verifyStreamErrors(t, cfg, wireBytes)
}

func writeSampleStream(t *testing.T, cfg StreamConfig) []byte {
	t.Helper()
	wSt, err := InitStreamState(cfg)
	if err != nil {
		t.Fatalf("InitStreamState: %v", err)
	}
	defer wSt.Destroy()
	var buf bytes.Buffer
	if err := wSt.WriteFrame(&buf, FrameData, []byte("chunk-1")); err != nil {
		t.Fatalf("WriteFrame data: %v", err)
	}
	if err := wSt.WriteFrame(&buf, FrameRekey, nil); err != nil {
		t.Fatalf("WriteFrame rekey: %v", err)
	}
	if wSt.Epoch() != 1 || wSt.Seq() != 0 {
		t.Fatalf("post-rekey epoch/seq = %d/%d, want 1/0", wSt.Epoch(), wSt.Seq())
	}
	if err := wSt.WriteFrame(&buf, FrameFinal, []byte("chunk-2")); err != nil {
		t.Fatalf("WriteFrame final: %v", err)
	}
	return buf.Bytes()
}

type expectedFrame struct {
	ft uint8
	pt string
}

func readSampleStream(t *testing.T, cfg StreamConfig, wireBytes []byte) {
	t.Helper()
	rSt, err := InitStreamState(cfg)
	if err != nil {
		t.Fatalf("reader InitStreamState: %v", err)
	}
	defer rSt.Destroy()
	rd := bytes.NewReader(wireBytes)
	assertFrame(t, rSt, rd, expectedFrame{FrameData, "chunk-1"})
	assertFrame(t, rSt, rd, expectedFrame{FrameRekey, ""})
	assertFrame(t, rSt, rd, expectedFrame{FrameFinal, "chunk-2"})
}

func assertFrame(t *testing.T, rSt *StreamState, rd *bytes.Reader, want expectedFrame) {
	t.Helper()
	ft, pt, err := rSt.ReadFrame(rd, false)
	if err != nil || ft != want.ft || string(pt) != want.pt {
		t.Fatalf("frame = (%d,%q,%v), want (%d,%q,nil)", ft, pt, err, want.ft, want.pt)
	}
}

func verifyStreamErrors(t *testing.T, cfg StreamConfig, wireBytes []byte) {
	t.Helper()
	rTrail, _ := InitStreamState(cfg)
	defer rTrail.Destroy()
	rdTrail := bytes.NewReader(append(append([]byte(nil), wireBytes...), 0x99))
	_, _, _ = rTrail.ReadFrame(rdTrail, false)
	_, _, _ = rTrail.ReadFrame(rdTrail, false)
	if _, _, err := rTrail.ReadFrame(rdTrail, false); !errors.Is(err, pqc.ErrTrailingData) {
		t.Fatalf("trailing byte err = %v, want ErrTrailingData", err)
	}

	rTrunc, _ := InitStreamState(cfg)
	defer rTrunc.Destroy()
	rdTrunc := bytes.NewReader(wireBytes[:len(wireBytes)-5])
	_, _, _ = rTrunc.ReadFrame(rdTrunc, false)
	_, _, _ = rTrunc.ReadFrame(rdTrunc, false)
	if _, _, err := rTrunc.ReadFrame(rdTrunc, false); !errors.Is(err, pqc.ErrTruncatedStream) {
		t.Fatalf("truncated err = %v, want ErrTruncatedStream", err)
	}
}

type failingWriter struct{ err error }

func (fw failingWriter) Write([]byte) (int, error) { return 0, fw.err }

type shortWriter struct{}

func (shortWriter) Write(p []byte) (int, error) {
	if len(p) > 0 {
		return len(p) - 1, nil
	}
	return 0, nil
}

type zeroProgressReader struct{}

func (zeroProgressReader) Read([]byte) (int, error) { return 0, nil }

func TestStreamFailClosedGuardsAndLimits(t *testing.T) {
	hdr := []byte("GPQC\x01\x02\x00\x03\x0001234567890123456789012345678901\x00\x00\x04\x00")
	key := make([]byte, 32)
	key[0] = 0x77
	cfg := StreamConfig{
		AEADID: pqc.AEADAES256GCMCTX, StreamHeader: hdr, StreamKey: key,
		UserAAD: []byte("guard"), MaxFramePayload: 1024,
	}
	verifyStreamPoisonAndRekeyGuards(t, cfg)
	verifyStreamCounterAndEOFGuards(t, cfg)
}

func verifyStreamPoisonAndRekeyGuards(t *testing.T, cfg StreamConfig) {
	t.Helper()
	wErr := errors.New("simulated io failure")
	wSt, _ := InitStreamState(cfg)
	if err := wSt.WriteFrame(failingWriter{err: wErr}, FrameData, []byte("first")); !errors.Is(err, wErr) {
		t.Fatalf("failing WriteFrame err = %v, want %v", err, wErr)
	}
	var sink bytes.Buffer
	if err := wSt.WriteFrame(&sink, FrameData, []byte("second")); !errors.Is(err, wErr) {
		t.Fatalf("poisoned retry err = %v, want %v", err, wErr)
	}
	if sink.Len() != 0 {
		t.Fatalf("poisoned writer emitted %d bytes", sink.Len())
	}

	wShort, _ := InitStreamState(cfg)
	if err := wShort.WriteFrame(shortWriter{}, FrameData, []byte("short")); !errors.Is(err, io.ErrShortWrite) {
		t.Fatalf("short WriteFrame err = %v, want io.ErrShortWrite", err)
	}
	if err := wShort.WriteFrame(&sink, FrameData, []byte("after-short")); !errors.Is(err, io.ErrShortWrite) {
		t.Fatalf("poisoned short retry err = %v, want io.ErrShortWrite", err)
	}

	wRekey, _ := InitStreamState(cfg)
	defer wRekey.Destroy()
	var buf bytes.Buffer
	if err := wRekey.WriteFrame(&buf, FrameRekey, nil); err != nil {
		t.Fatalf("first Rekey: %v", err)
	}
	if err := wRekey.WriteFrame(&buf, FrameRekey, nil); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("consecutive writer Rekey err = %v, want ErrInvalidInput", err)
	}
	rRekey, _ := InitStreamState(cfg)
	defer rRekey.Destroy()
	rRekey.lastWasRekey = true
	if _, _, err := rRekey.ReadFrame(bytes.NewReader(buf.Bytes()), false); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("consecutive reader Rekey err = %v, want ErrOpenFailed", err)
	}
}

func verifyStreamCounterAndEOFGuards(t *testing.T, cfg StreamConfig) {
	t.Helper()
	rLim, _ := InitStreamState(cfg)
	defer rLim.Destroy()
	rLim.seq = aesGCMAutoRekeySeq
	fakeDataHdr := []byte{0, 0, 0, 1, FrameData}
	if _, _, err := rLim.ReadFrame(bytes.NewReader(fakeDataHdr), false); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("reader auto-rekey bypass err = %v, want ErrOpenFailed", err)
	}

	wEpoch, _ := InitStreamState(cfg)
	defer wEpoch.Destroy()
	wEpoch.epoch = ^uint64(0)
	if err := wEpoch.rotateKey(); !errors.Is(err, pqc.ErrMessageTooLarge) {
		t.Fatalf("epoch overflow err = %v, want ErrMessageTooLarge", err)
	}
	if err := CheckNoTrailingData(zeroProgressReader{}); !errors.Is(err, io.ErrNoProgress) {
		t.Fatalf("zeroProgressReader err = %v, want io.ErrNoProgress", err)
	}
}
