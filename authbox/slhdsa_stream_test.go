package authbox

import (
	"bytes"
	"encoding/binary"
	"errors"
	"io"
	"testing"
	"time"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/boxaead"
	"gosuda.org/pqc/internal/wire"
)

const (
	slhTestDelegateLen = 29866
	slhTestChunkPrefix = 29796

	slhTestFrameData     = 0x00
	slhTestFrameFinal    = 0x01
	slhTestFrameDelegate = 0x03
)

type slhStreamTest struct {
	profile slhProfileTest
	sender  *SigningKey
	recip   *RecipientPrivateKey
	aad     []byte
}

func newSLHStreamTest(t testing.TB, p slhProfileTest) slhStreamTest {
	t.Helper()
	s := p.suite(t)
	sender, err := s.GenerateSigningKey()
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(sender.Destroy)
	return slhStreamTest{profile: p, sender: sender, recip: newSLHTestRecipient(t, s), aad: []byte("stream AAD")}
}

func TestSLHDSAAuthStreams(t *testing.T) {
	t.Parallel()
	for _, p := range slhTestProfiles() {
		t.Run(p.params.String(), func(t *testing.T) {
			t.Parallel()
			st := newSLHStreamTest(t, p)
			st.verifyWriteFailure(t)
			t.Run("direct", func(t *testing.T) { st.verifyStream(t, false) })
			t.Run("delegated", func(t *testing.T) { st.verifyStream(t, true) })
		})
	}
}

func (st slhStreamTest) headerLen() int { return 2 + st.profile.encLen + 4 }

func (st slhStreamTest) verifyStream(t *testing.T, delegated bool) {
	t.Helper()
	// An exact chunk is buffered until Close. Cross the boundary to exercise
	// both Data and Final with each signing key.
	pt := bytes.Repeat([]byte{0xa7}, slhTestChunkSize+1)
	raw := st.writeStream(t, pt, delegated)
	st.verifyRawFrames(t, raw, pt, delegated)
	src := bytes.NewReader(raw)
	sr, err := st.recip.NewReaderFrom(src, st.sender.VerifyKey(), st.aad, slhStreamOpts(delegated)...)
	if err != nil {
		t.Fatal(err)
	}
	defer sr.Destroy()
	got, err := io.ReadAll(sr)
	if err != nil || !bytes.Equal(got, pt) {
		t.Fatalf("signed stream round trip: %v", err)
	}
	if delegated {
		// Cut one byte off the first (Delegate) frame, before any chunks.
		cut := st.headerLen() + 5 + slhTestDelegateLen + st.profile.tagLen - 1
		if err := st.readStream(raw[:cut]); !errors.Is(err, pqc.ErrTruncatedStream) {
			t.Fatalf("truncated Delegate: %v", err)
		}
	} else {
		st.verifyStreamRejections(t, raw)
	}
}

func slhStreamOpts(delegated bool) []StreamOption {
	opts := []StreamOption{WithChunkSize(slhTestChunkSize)}
	if delegated {
		opts = append(opts, WithEphemeralDelegate())
	}
	return opts
}

func (st slhStreamTest) writeStream(t *testing.T, pt []byte, delegated bool) []byte {
	t.Helper()
	var dst bytes.Buffer
	sw, err := st.sender.NewWriterTo(&dst, st.recip.PublicKey(), st.aad, slhStreamOpts(delegated)...)
	if err != nil {
		t.Fatal(err)
	}
	defer sw.Destroy()
	if delegated {
		// Data and Final must use the same-algorithm ephemeral key, not the long-term key.
		st.sender.Destroy()
	}
	if n, err := sw.Write(pt); err != nil || n != len(pt) {
		t.Fatalf("Write = (%d, %v)", n, err)
	}
	if err := sw.Close(); err != nil {
		t.Fatal(err)
	}
	return dst.Bytes()
}

func (st slhStreamTest) verifyRawFrames(t *testing.T, raw, pt []byte, delegated bool) {
	t.Helper()
	headerLen := st.checkStreamHeader(t, raw, delegated)
	aead := st.openStreamAEAD(t, raw[:headerLen])
	defer aead.Destroy()
	reader := bytes.NewReader(raw[headerLen:])
	if delegated {
		inner := readSLHRawFrame(t, raw, slhRawFrame{aead, reader, slhTestFrameDelegate, slhTestDelegateLen, st.profile.tagLen})
		checkSLHDelegateLayout(t, inner, st.profile.alg)
	}
	data := readSLHRawFrame(t, raw, slhRawFrame{aead, reader, slhTestFrameData, slhTestChunkPrefix + slhTestChunkSize, st.profile.tagLen})
	checkSLHChunkLayout(t, data, pt[:slhTestChunkSize])
	pt = pt[slhTestChunkSize:]
	final := readSLHRawFrame(t, raw, slhRawFrame{aead, reader, slhTestFrameFinal, slhTestChunkPrefix + len(pt), st.profile.tagLen})
	checkSLHChunkLayout(t, final, pt)
}

func (st slhStreamTest) checkStreamHeader(t *testing.T, raw []byte, delegated bool) int {
	t.Helper()
	end := st.headerLen()
	mode := byte(0x31)
	if delegated {
		mode = 0x32
	}
	if len(raw) < end || raw[0] != mode || raw[1] != st.profile.id || binary.BigEndian.Uint32(raw[end-4:end]) != slhTestChunkSize {
		t.Fatal("unexpected v3 Authbox stream header")
	}
	return end
}

func checkSLHDelegateLayout(t *testing.T, inner []byte, alg uint16) {
	t.Helper()
	if binary.BigEndian.Uint16(inner[:2]) != alg || binary.BigEndian.Uint32(inner[2:6]) != slhTestPKSize ||
		binary.BigEndian.Uint32(inner[70:74]) != slhTestSigSize {
		t.Fatal("unexpected standalone SLH-DSA Delegate layout")
	}
}

func checkSLHChunkLayout(t *testing.T, inner, plaintext []byte) {
	t.Helper()
	if binary.BigEndian.Uint32(inner[:4]) != slhTestSigSize || !bytes.Equal(inner[slhTestChunkPrefix:], plaintext) {
		t.Fatal("unexpected standalone SLH-DSA chunk layout")
	}
}

func (st slhStreamTest) openStreamAEAD(t *testing.T, header []byte) *boxaead.StreamState {
	t.Helper()
	_, streamKey, err := openAuthStreamHeader(authStreamOpenArgs{
		senderVK: st.sender.VerifyKey(), recipSK: st.recip, hdr: header, aad: st.aad,
		res: wire.StreamHeaderResult{EncOrSalt: header[2 : len(header)-4], ChunkSize: slhTestChunkSize},
	})
	if err != nil {
		t.Fatal(err)
	}
	defer clear(streamKey[:])
	aead, err := boxaead.InitStreamState(boxaead.StreamConfig{
		AEADID: st.recip.Suite().Spec().AEAD, StreamHeader: header, StreamKey: streamKey[:],
		UserAAD: st.aad, MaxFramePayload: slhTestChunkSize + slhTestChunkPrefix,
	})
	if err != nil {
		t.Fatal(err)
	}
	return aead
}

type slhRawFrame struct {
	aead    *boxaead.StreamState
	src     *bytes.Reader
	kind    byte
	bodyLen int
	tagLen  int
}

func readSLHRawFrame(t *testing.T, raw []byte, f slhRawFrame) []byte {
	t.Helper()
	off := len(raw) - f.src.Len()
	if f.src.Len() < 5 || int(binary.BigEndian.Uint32(raw[off:off+4])) != f.bodyLen || raw[off+4] != f.kind {
		t.Fatalf("unexpected wire header for frame %d", f.kind)
	}
	before := f.src.Len()
	kind, body, err := f.aead.ReadFrame(f.src, f.kind == slhTestFrameDelegate)
	if err != nil || kind != f.kind || len(body) != f.bodyLen || before-f.src.Len() != 5+f.bodyLen+f.tagLen {
		t.Fatalf("unexpected wire body or tag for frame %d: %v", f.kind, err)
	}
	return body
}

func (st slhStreamTest) verifyStreamRejections(t *testing.T, raw []byte) {
	t.Helper()
	hdrEnd := st.headerLen()
	for _, truncated := range [][]byte{raw[:hdrEnd-1], raw[:hdrEnd], raw[:len(raw)-1]} {
		if err := st.readStream(truncated); !errors.Is(err, pqc.ErrTruncatedStream) {
			t.Fatalf("stream truncated at byte %d: %v", len(truncated), err)
		}
	}
	oversized := append(bytes.Clone(raw[:hdrEnd]), 0, 0, 0, 0, slhTestFrameData)
	binary.BigEndian.PutUint32(oversized[hdrEnd:], slhTestChunkPrefix+slhTestChunkSize+1)
	// Only a header is present: rejecting a missing body instead would report truncation.
	if err := st.readStream(oversized); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("oversized frame before reading body: %v", err)
	}
	if err := st.readStream([]byte{0x31, st.profile.id ^ 1}); !errors.Is(err, pqc.ErrSuiteMismatch) {
		t.Fatalf("cross-suite stream: %v", err)
	}
}

func (st slhStreamTest) readStream(raw []byte) error {
	sr, err := st.recip.NewReaderFrom(bytes.NewReader(raw), st.sender.VerifyKey(), st.aad)
	if err != nil {
		return err
	}
	defer sr.Destroy()
	_, err = io.Copy(io.Discard, sr)
	return err
}

type slhStreamFailSink struct {
	fail  bool
	bytes int
}

func (s *slhStreamFailSink) Write(p []byte) (int, error) {
	if s.fail {
		return 0, io.ErrClosedPipe
	}
	s.bytes += len(p)
	return len(p), nil
}

func (st slhStreamTest) verifyWriteFailure(t *testing.T) {
	t.Helper()
	dst := &slhStreamFailSink{fail: true}
	if _, err := st.sender.NewWriterTo(dst, st.recip.PublicKey(), st.aad, WithChunkSize(slhTestChunkSize-1)); !errors.Is(err, pqc.ErrInvalidInput) || dst.bytes != 0 {
		t.Fatalf("invalid stream options before writing: %v", err)
	}
	sw, err := st.sender.NewWriterTo(dst, st.recip.PublicKey(), st.aad, slhStreamOpts(true)...)
	if sw != nil || !errors.Is(err, io.ErrClosedPipe) || dst.bytes != 0 {
		t.Fatalf("write failure before delegation: %v", err)
	}
}

func BenchmarkSLHDSAAuthStream64KiB(b *testing.B) {
	pt := make([]byte, slhTestChunkSize)
	for _, p := range slhTestProfiles() {
		b.Run(p.params.String(), func(b *testing.B) {
			newSLHStreamTest(b, p).benchmarkChunk(b, pt)
		})
	}
}

func (st slhStreamTest) benchmarkChunk(b *testing.B, pt []byte) {
	var writeTime, closeTime time.Duration
	var wireBytes int
	b.SetBytes(int64(len(pt)))
	b.ReportAllocs()
	for b.Loop() {
		dst := new(slhStreamFailSink)
		sw, err := st.sender.NewWriterTo(dst, st.recip.PublicKey(), st.aad, WithChunkSize(slhTestChunkSize))
		if err != nil {
			b.Fatal(err)
		}
		start := time.Now()
		_, err = sw.Write(pt)
		writeTime += time.Since(start)
		if err != nil {
			sw.Destroy()
			b.Fatal(err)
		}
		start = time.Now()
		err = sw.Close()
		closeTime += time.Since(start)
		if err != nil {
			b.Fatal(err)
		}
		wireBytes += dst.bytes
	}
	b.ReportMetric(float64(writeTime.Nanoseconds())/float64(b.N), "ns/buffer")
	b.ReportMetric(float64(closeTime.Nanoseconds())/float64(b.N), "ns/sign-and-close")
	b.ReportMetric(float64(wireBytes)/float64(b.N)-float64(len(pt)), "wire-overhead-B/op")
}
