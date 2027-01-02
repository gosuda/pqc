package cascade_test

import (
	"bytes"
	"errors"
	"io"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/cascade"
)

func newStreamPair(t *testing.T) sessionPair {
	t.Helper()
	s := cascade.Default()
	a, b := mustIdentity(t, s), mustIdentity(t, s)
	return runIKHandshake(t, cascade.ClientConfig{Identity: a, Peer: cascade.PinnedPeer(b.PublicKey())}, cascade.ServerConfig{Identity: b, Peer: cascade.AnyPeer()})
}

func TestMalformedDatagramDoesNotClaimStream(t *testing.T) {
	sp := newStreamPair(t)
	buf := make([]byte, 256)
	if _, err := sp.iSess.Seal(make([]byte, 1<<20+1), nil); !errors.Is(err, pqc.ErrMessageTooLarge) {
		t.Fatal(err)
	}
	if _, err := sp.iSess.AppendSeal(buf[:0], buf[:32], nil); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatal(err)
	}
	if _, _, err := sp.rSess.Open(buf[:1], nil); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatal(err)
	}
	if _, _, err := sp.rSess.AppendOpen(buf[:0], buf, nil); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatal(err)
	}
	assertDefaultStreamInterop(t, sp, false)
}

func TestInvalidStreamLimitsLeaveDatagramsAvailable(t *testing.T) {
	sp := newStreamPair(t)
	if _, err := sp.iSess.NewWriterWithConfig(io.Discard, nil, cascade.WriterConfig{ChunkSize: 1}); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatal(err)
	}
	if _, err := sp.rSess.NewReaderWithConfig(bytes.NewReader(nil), nil, cascade.ReaderConfig{MaxFrameSize: 1}); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatal(err)
	}
	packet := mustSeal(t, sp.iSess, []byte("ok"), nil)
	if _, got, err := sp.rSess.Open(packet, nil); err != nil || string(got) != "ok" {
		t.Fatalf("datagram after invalid stream sizes: %v", err)
	}
}

func TestReadRecognizesAuthenticatedClose(t *testing.T) {
	for _, mode := range []string{"valid", "truncated", "mutated", "abort", "destroy"} {
		t.Run(mode, func(t *testing.T) { checkObservedRead(t, mode) })
	}
}

func streamBoundaryCase(data []byte, mode string) ([]byte, error) {
	var want error
	switch mode {
	case "truncated":
		data = data[:len(data)-1]
		want = pqc.ErrTruncatedStream
	case "mutated":
		data[len(data)-1] ^= 1
		want = pqc.ErrOpenFailed
	case "abort":
		want = pqc.ErrStreamIncomplete
	case "destroy":
		want = pqc.ErrKeyDestroyed
	}
	return data, want
}

func checkObservedRead(t *testing.T, mode string) {
	t.Helper()
	sp := newStreamPair(t)
	data, want := streamBoundaryCase(streamBytesForVerify(t, sp.iSess), mode)
	src := &observedStreamSource{Reader: bytes.NewReader(data)}
	r, err := sp.rSess.NewReader(src, nil)
	if err != nil {
		t.Fatal(err)
	}
	defer r.Abort()
	switch mode {
	case "abort":
		if err := r.Abort(); err != nil {
			t.Fatal(err)
		}
	case "destroy":
		sp.rSess.Destroy()
		if _, err := r.Read(make([]byte, 1)); !errors.Is(err, want) {
			t.Fatal(err)
		}
	default:
		checkBufferedRead(t, r, want)
	}
	assertStreamClosed(t, r, src, want)
	reads := src.reads
	if err := r.VerifyEnd(); !errors.Is(err, want) || reads != src.reads || r.Complete() != (want == nil) {
		t.Fatalf("terminal result changed after Close: %v", err)
	}
}

func checkBufferedRead(t *testing.T, r *cascade.StreamReader, want error) {
	t.Helper()
	var first [1]byte
	if n, err := r.Read(first[:]); n != 1 || err != nil || r.Complete() {
		t.Fatalf("initial byte: %d, %v", n, err)
	}
	rest, err := io.ReadAll(r)
	if !errors.Is(err, want) || first[0] != 'x' || !bytes.Equal(rest, bytes.Repeat([]byte{'x'}, 2047)) {
		t.Fatalf("authenticated output: %d bytes, %v", 1+len(rest), err)
	}
	checkTerminalRead(t, r, want)
}

func checkTerminalRead(t *testing.T, r *cascade.StreamReader, want error) {
	t.Helper()
	var tail [1]byte
	n, err := r.Read(tail[:])
	if want == nil {
		want = io.EOF
	}
	if n != 0 || !errors.Is(err, want) {
		t.Fatalf("post-terminal read: %d bytes, %v", n, err)
	}
}
