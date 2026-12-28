package boxaead

import (
	"bytes"
	"encoding/binary"
	"errors"
	"io"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/wire"
)

func TestSingleShotAllAEADs(t *testing.T) {
	aeads := []pqc.AEADID{
		pqc.AEADAEGIS256CMT,
		pqc.AEADXAES256GCMCTX,
		pqc.AEADXChaCha20Poly1305CTX,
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
		pqc.AEADXAES256GCMCTX,
		pqc.AEADXChaCha20Poly1305CTX,
	} {
		verifyStreamAEAD(t, id)
	}
	if _, err := InitStreamState(StreamConfig{
		AEADID: pqc.AEADAES256GCMSIVDetCTX, StreamHeader: []byte{0x20, 0x05},
		StreamKey: make([]byte, 32), MaxFramePayload: 1024,
	}); !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("det stream init err = %v, want ErrUnsupportedSuite", err)
	}
}

func makeV2StreamHeader(mode pqc.Mode, suiteID pqc.SuiteID, chunkSize uint32) []byte {
	spec, _ := pqc.LookupSuiteSpec(suiteID)
	sh := wire.EncodeStartHeader(wire.StartHeader{Version: pqc.WireVersion, Mode: mode, SuiteID: suiteID})
	hdr := make([]byte, wire.StartHeaderSize+spec.EncOrSaltSize+4)
	copy(hdr[:wire.StartHeaderSize], sh[:])
	binary.BigEndian.PutUint32(hdr[wire.StartHeaderSize+spec.EncOrSaltSize:], chunkSize)
	return hdr
}

func verifyStreamAEAD(t *testing.T, id pqc.AEADID) {
	t.Helper()
	suiteID := pqc.SuiteSecretBoxAEGIS256CMT
	if id == pqc.AEADXAES256GCMCTX {
		suiteID = pqc.SuiteSecretBoxXAES256GCMCTX
	} else if id == pqc.AEADXChaCha20Poly1305CTX {
		suiteID = pqc.SuiteSecretBoxXChaCha20CTX
	}
	hdr := makeV2StreamHeader(pqc.ModeStream, suiteID, 1024)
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
	if wSt.Epoch() != 1 || wSt.Seq() != 0 || wSt.EpochBytes() != 0 {
		t.Fatalf("post-rekey epoch/seq/bytes = %d/%d/%d, want 1/0/0", wSt.Epoch(), wSt.Seq(), wSt.EpochBytes())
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
	hdr := makeV2StreamHeader(pqc.ModeStream, pqc.SuiteSecretBoxXAES256GCMCTX, 1024)
	key := make([]byte, 32)
	key[0] = 0x77
	cfg := StreamConfig{
		AEADID: pqc.AEADXAES256GCMCTX, StreamHeader: hdr, StreamKey: key,
		UserAAD: []byte("guard"), MaxFramePayload: 1024,
	}
	verifyStreamPoisonAndRekeyGuards(t, cfg)
	verifyStreamCounterAndByteAutoRekey(t, cfg)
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

func verifyStreamCounterAndByteAutoRekey(t *testing.T, cfg StreamConfig) {
	t.Helper()
	if aesGCMAutoRekeySeq != 1<<23 || aesGCMAutoRekeyBytes != 1<<34 {
		t.Fatalf("unexpected auto-rekey limits: seq=%d bytes=%d", aesGCMAutoRekeySeq, aesGCMAutoRekeyBytes)
	}
	// Reader rejects FrameData once seq hits 1<<23.
	rLimSeq, _ := InitStreamState(cfg)
	defer rLimSeq.Destroy()
	rLimSeq.seq = aesGCMAutoRekeySeq
	fakeDataHdr := []byte{0, 0, 0, 1, FrameData}
	if _, _, err := rLimSeq.ReadFrame(bytes.NewReader(fakeDataHdr), false); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("reader seq auto-rekey bypass err = %v, want ErrOpenFailed", err)
	}

	// Reader rejects FrameData once epochBytes hits 1<<34.
	rLimBytes, _ := InitStreamState(cfg)
	defer rLimBytes.Destroy()
	rLimBytes.epochBytes = aesGCMAutoRekeyBytes
	if _, _, err := rLimBytes.ReadFrame(bytes.NewReader(fakeDataHdr), false); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("reader byte auto-rekey bypass err = %v, want ErrOpenFailed", err)
	}

	// Writer auto-emits FrameRekey when epochBytes reaches 1<<34, resetting seq and epochBytes.
	verifyWriterAutoRekeyOnBytes(t, cfg)
	verifyEpochOverflowAndTrailing(t, cfg)
}

func mustInitStreamState(t *testing.T, cfg StreamConfig) *StreamState {
	t.Helper()
	st, err := InitStreamState(cfg)
	if err != nil {
		t.Fatalf("InitStreamState: %v", err)
	}
	return st
}

func verifyWriterAutoRekeyOnBytes(t *testing.T, cfg StreamConfig) {
	t.Helper()
	wSt := mustInitStreamState(t, cfg)
	defer wSt.Destroy()
	rSt := mustInitStreamState(t, cfg)
	defer rSt.Destroy()

	// Advance both sides to 4 bytes below the 16 GiB limit after 1 frame.
	var wireBuf bytes.Buffer
	if err := wSt.WriteFrame(&wireBuf, FrameData, []byte("seed")); err != nil {
		t.Fatalf("seed WriteFrame: %v", err)
	}
	assertFrame(t, rSt, bytes.NewReader(wireBuf.Bytes()), expectedFrame{FrameData, "seed"})
	wireBuf.Reset()

	wSt.epochBytes = aesGCMAutoRekeyBytes - 4
	rSt.epochBytes = aesGCMAutoRekeyBytes - 4
	if err := wSt.WriteFrame(&wireBuf, FrameData, []byte("fill")); err != nil {
		t.Fatalf("fill WriteFrame: %v", err)
	}
	if !wSt.NeedsAutoRekey() || wSt.EpochBytes() != aesGCMAutoRekeyBytes {
		t.Fatalf("expected NeedsAutoRekey after hitting 1<<34 bytes: epochBytes=%d", wSt.EpochBytes())
	}
	if err := wSt.WriteFrame(&wireBuf, FrameFinal, []byte("after-auto-rekey")); err != nil {
		t.Fatalf("post-threshold WriteFrame: %v", err)
	}

	rd := bytes.NewReader(wireBuf.Bytes())
	assertFrame(t, rSt, rd, expectedFrame{FrameData, "fill"})
	assertFrame(t, rSt, rd, expectedFrame{FrameRekey, ""})
	if rSt.Epoch() != 1 || rSt.Seq() != 0 || rSt.EpochBytes() != 0 {
		t.Fatalf("reader post-auto-rekey state = epoch:%d seq:%d bytes:%d", rSt.Epoch(), rSt.Seq(), rSt.EpochBytes())
	}
	assertFrame(t, rSt, rd, expectedFrame{FrameFinal, "after-auto-rekey"})
}

func verifyEpochOverflowAndTrailing(t *testing.T, cfg StreamConfig) {
	t.Helper()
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

func TestReadValidatedStreamHeader(t *testing.T) {
	spec, _ := pqc.LookupSuiteSpec(pqc.SuiteSecretBoxXAES256GCMCTX)
	hdr := makeV2StreamHeader(pqc.ModeStream, spec.ID, 4096)
	raw, res, err := ReadValidatedStreamHeader(bytes.NewReader(hdr), pqc.ModeStream, spec)
	if err != nil || !bytes.Equal(raw, hdr) || res.ChunkSize != 4096 || len(res.EncOrSalt) != 24 {
		t.Fatalf("ReadValidatedStreamHeader valid failed: (%x, %+v, %v)", raw, res, err)
	}
	otherSpec, _ := pqc.LookupSuiteSpec(pqc.SuiteSecretBoxAEGIS256CMT)
	if _, _, err := ReadValidatedStreamHeader(bytes.NewReader(hdr), pqc.ModeStream, otherSpec); !errors.Is(err, pqc.ErrSuiteMismatch) {
		t.Fatalf("cross-suite stream header err = %v, want ErrSuiteMismatch", err)
	}
	authSpec, _ := pqc.LookupSuiteSpec(pqc.SuiteAuthBoxMLDSA87P521MLKEM1024)
	authHdr := makeV2StreamHeader(pqc.ModeStreamDelegate, authSpec.ID, 65536)
	if _, _, err := ReadValidatedStreamHeaderModes(bytes.NewReader(authHdr), authSpec, pqc.ModeStream, pqc.ModeStreamDelegate); err != nil {
		t.Fatalf("ReadValidatedStreamHeaderModes auth delegate failed: %v", err)
	}
}

func TestWriteFrameInvalidInputBeforeAutoRekey(t *testing.T) {
	hdr := makeV2StreamHeader(pqc.ModeStream, pqc.SuiteSecretBoxXAES256GCMCTX, 1024)
	key := make([]byte, 32)
	key[0] = 0x33
	cfg := StreamConfig{
		AEADID: pqc.AEADXAES256GCMCTX, StreamHeader: hdr, StreamKey: key,
		UserAAD: []byte("auto-rekey-guard"), MaxFramePayload: 1024,
	}
	wSt := mustInitStreamState(t, cfg)
	defer wSt.Destroy()
	wSt.epochBytes = aesGCMAutoRekeyBytes
	if !wSt.NeedsAutoRekey() {
		t.Fatal("expected NeedsAutoRekey() == true")
	}
	var sink bytes.Buffer
	if err := wSt.WriteFrame(&sink, FrameData, nil); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("empty FrameData err = %v, want ErrInvalidInput", err)
	}
	if err := wSt.WriteFrame(&sink, FrameData, make([]byte, 1025)); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("oversized FrameData err = %v, want ErrInvalidInput", err)
	}
	if err := wSt.WriteFrame(nil, FrameData, []byte("ok")); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("nil writer err = %v, want ErrInvalidInput", err)
	}
	if sink.Len() != 0 || wSt.Epoch() != 0 || wSt.LastWasRekey() {
		t.Fatalf("invalid WriteFrame mutated stream: wrote=%d epoch=%d lastWasRekey=%v", sink.Len(), wSt.Epoch(), wSt.LastWasRekey())
	}
}

func TestChunkWriterBackToBackRekeyNonPoisoning(t *testing.T) {
	hdr := makeV2StreamHeader(pqc.ModeStream, pqc.SuiteSecretBoxAEGIS256CMT, 1024)
	key := make([]byte, 32)
	key[0] = 0x44
	cfg := StreamConfig{
		AEADID: pqc.AEADAEGIS256CMT, StreamHeader: hdr, StreamKey: key,
		UserAAD: []byte("rekey-health"), MaxFramePayload: 1024,
	}
	wSt := mustInitStreamState(t, cfg)
	var wireBuf bytes.Buffer
	cw := NewChunkWriter(&wireBuf, wSt, 1024)
	if _, err := cw.Write([]byte("before-rekey ")); err != nil {
		t.Fatalf("Write before rekey: %v", err)
	}
	if err := cw.Rekey(); err != nil {
		t.Fatalf("first Rekey: %v", err)
	}
	beforeLen := wireBuf.Len()
	if err := cw.Rekey(); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("back-to-back Rekey err = %v, want ErrInvalidInput", err)
	}
	if wireBuf.Len() != beforeLen {
		t.Fatalf("back-to-back Rekey emitted %d extra bytes", wireBuf.Len()-beforeLen)
	}
	if _, err := cw.Write([]byte("after-rekey")); err != nil {
		t.Fatalf("Write after rejected Rekey: %v", err)
	}
	if err := cw.Close(); err != nil {
		t.Fatalf("Close after rejected Rekey: %v", err)
	}
	rSt := mustInitStreamState(t, cfg)
	defer rSt.Destroy()
	cr := NewChunkReader(bytes.NewReader(wireBuf.Bytes()), rSt)
	got, err := io.ReadAll(cr)
	if err != nil || string(got) != "before-rekey after-rekey" {
		t.Fatalf("ChunkReader = (%q, %v), want (%q, nil)", got, err, "before-rekey after-rekey")
	}
}

func TestStreamMaxUint64SaturationFailsBeforeWrite(t *testing.T) {
	hdr := makeV2StreamHeader(pqc.ModeStream, pqc.SuiteSecretBoxAEGIS256CMT, 1024)
	key := make([]byte, 32)
	key[0] = 0x88
	cfg := StreamConfig{
		AEADID: pqc.AEADAEGIS256CMT, StreamHeader: hdr, StreamKey: key,
		UserAAD: []byte("saturation"), MaxFramePayload: 1024,
	}

	wEpoch := mustInitStreamState(t, cfg)
	defer wEpoch.Destroy()
	wEpoch.epoch = ^uint64(0)
	var epochBuf bytes.Buffer
	if err := wEpoch.WriteFrame(&epochBuf, FrameRekey, nil); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("MaxUint64 epoch WriteFrame(Rekey) err = %v, want ErrInvalidInput", err)
	}
	if epochBuf.Len() != 0 {
		t.Fatalf("MaxUint64 epoch emitted %d bytes", epochBuf.Len())
	}

	wSeq := mustInitStreamState(t, cfg)
	defer wSeq.Destroy()
	wSeq.seq = ^uint64(0)
	var seqBuf bytes.Buffer
	if err := wSeq.WriteFrame(&seqBuf, FrameData, []byte("x")); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("MaxUint64 seq WriteFrame(Data) err = %v, want ErrInvalidInput", err)
	}
	if seqBuf.Len() != 0 {
		t.Fatalf("MaxUint64 seq emitted %d bytes", seqBuf.Len())
	}

	rEpoch := mustInitStreamState(t, cfg)
	defer rEpoch.Destroy()
	rEpoch.epoch = ^uint64(0)
	if _, _, err := rEpoch.ReadFrame(bytes.NewReader([]byte{0, 0, 0, 0, FrameRekey}), false); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("MaxUint64 epoch ReadFrame(Rekey) err = %v, want ErrOpenFailed", err)
	}

	rSeq := mustInitStreamState(t, cfg)
	defer rSeq.Destroy()
	rSeq.seq = ^uint64(0)
	if _, _, err := rSeq.ReadFrame(bytes.NewReader([]byte{0, 0, 0, 1, FrameData}), false); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("MaxUint64 seq ReadFrame(Data) err = %v, want ErrOpenFailed", err)
	}
}
