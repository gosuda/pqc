package cascade_test

import (
	"bytes"
	"errors"
	"io"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/cascade"
)

// observedStreamSource lets the test distinguish an idle Complete from a read.
type observedStreamSource struct {
	*bytes.Reader
	reads int
}

func (s *observedStreamSource) Read(p []byte) (int, error) {
	s.reads++
	return s.Reader.Read(p)
}

func TestCascadeVerifyEnd(t *testing.T) {
	s := cascade.Default()
	alice, bob := mustIdentity(t, s), mustIdentity(t, s)
	for _, tc := range []struct {
		name string
		cut  int
		want error
	}{
		{"complete", 0, nil},
		{"cut-close", 1, pqc.ErrTruncatedStream},
	} {
		t.Run(tc.name, func(t *testing.T) {
			sp := runIKHandshake(t,
				cascade.ClientConfig{Identity: alice, Peer: cascade.PinnedPeer(bob.PublicKey())},
				cascade.ServerConfig{Identity: bob, Peer: cascade.AnyPeer()},
			)
			wire := streamBytesForVerify(t, sp.iSess)
			src := &observedStreamSource{Reader: bytes.NewReader(wire[:len(wire)-tc.cut])}
			if _, err := sp.rSess.NewReaderWithConfig(src, nil, cascade.ReaderConfig{MaxFrameSize: -1}); !errors.Is(err, pqc.ErrInvalidInput) {
				t.Fatalf("NewReaderWithConfig(-1) = %v", err)
			}
			r, err := sp.rSess.NewReaderWithConfig(src, nil, cascade.ReaderConfig{MaxFrameSize: 1024})
			if err != nil {
				t.Fatal(err)
			}
			defer r.Abort()
			assertStreamVerified(t, r, src, tc.want)
		})
	}
}

func TestWriterAfterReaderShutdown(t *testing.T) {
	s := cascade.Default()
	alice, bob := mustIdentity(t, s), mustIdentity(t, s)
	for _, existing := range []bool{false, true} {
		for _, truncated := range []bool{false, true} {
			sp := runIKHandshake(t,
				cascade.ClientConfig{Identity: alice, Peer: cascade.PinnedPeer(bob.PublicKey())},
				cascade.ServerConfig{Identity: bob, Peer: cascade.AnyPeer()},
			)
			checkReaderShutdown(t, sp, existing, truncated)
		}
	}
}

func checkReaderShutdown(t *testing.T, sp sessionPair, existing, truncated bool) {
	t.Helper()
	var reply bytes.Buffer
	var w *cascade.StreamWriter
	if existing {
		var err error
		w, err = sp.rSess.NewWriter(&reply, nil)
		if err != nil {
			t.Fatal(err)
		}
		defer w.Abort()
	}
	wire := streamBytesForVerify(t, sp.iSess)
	var want error
	if truncated {
		wire = wire[:len(wire)-1]
		want = pqc.ErrTruncatedStream
	}
	r, err := sp.rSess.NewReader(bytes.NewReader(wire), nil)
	if err != nil {
		t.Fatal(err)
	}
	defer r.Abort()
	if err := r.VerifyEnd(); !errors.Is(err, want) {
		t.Fatalf("VerifyEnd: got %v, want %v", err, want)
	}
	if existing {
		verifyReply(t, sp.iSess, w, &reply)
	} else if _, err := sp.rSess.NewWriter(&reply, nil); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("new writer after reader shutdown: %v", err)
	}
}

func verifyReply(t *testing.T, peer *cascade.Session, w *cascade.StreamWriter, reply *bytes.Buffer) {
	t.Helper()
	if _, err := w.Write([]byte("reply")); err != nil {
		t.Fatal(err)
	}
	if err := w.Close(); err != nil {
		t.Fatal(err)
	}
	r, err := peer.NewReader(reply, nil)
	if err != nil {
		t.Fatal(err)
	}
	defer r.Abort()
	if msg, err := io.ReadAll(r); err != nil || string(msg) != "reply" {
		t.Fatalf("existing writer reply: %q, %v", msg, err)
	}
}

func TestCascadeZeroStreamConfig(t *testing.T) {
	s := cascade.Default()
	alice, bob := mustIdentity(t, s), mustIdentity(t, s)
	for _, writerConfig := range []bool{false, true} {
		sp := runIKHandshake(t,
			cascade.ClientConfig{Identity: alice, Peer: cascade.PinnedPeer(bob.PublicKey())},
			cascade.ServerConfig{Identity: bob, Peer: cascade.AnyPeer()},
		)
		assertDefaultStreamInterop(t, sp, writerConfig)
	}
}

func assertDefaultStreamInterop(t *testing.T, sp sessionPair, writerConfig bool) {
	t.Helper()
	var wire bytes.Buffer
	var writer *cascade.StreamWriter
	var reader *cascade.StreamReader
	var err error
	if writerConfig {
		writer, err = sp.iSess.NewWriterWithConfig(&wire, nil, cascade.WriterConfig{})
	} else {
		writer, err = sp.iSess.NewWriter(&wire, nil)
	}
	if err != nil {
		t.Fatal(err)
	}
	defer writer.Abort()
	if _, err := writer.Write([]byte("default configuration")); err != nil {
		t.Fatal(err)
	}
	if err := writer.Close(); err != nil {
		t.Fatal(err)
	}
	if writerConfig {
		reader, err = sp.rSess.NewReader(&wire, nil)
	} else {
		reader, err = sp.rSess.NewReaderWithConfig(&wire, nil, cascade.ReaderConfig{})
	}
	if err != nil {
		t.Fatal(err)
	}
	defer reader.Abort()
	got, err := io.ReadAll(reader)
	if err != nil || string(got) != "default configuration" {
		t.Fatalf("ReadAll = (%q, %v)", got, err)
	}
}

func streamBytesForVerify(t *testing.T, s *cascade.Session) []byte {
	t.Helper()
	var wire bytes.Buffer
	if _, err := s.NewWriterWithConfig(&wire, nil, cascade.WriterConfig{ChunkSize: -1}); !errors.Is(err, pqc.ErrInvalidInput) || wire.Len() != 0 {
		t.Fatalf("NewWriterWithConfig(-1) = %v, wrote %d bytes", err, wire.Len())
	}
	w, err := s.NewWriterWithConfig(&wire, nil, cascade.WriterConfig{ChunkSize: 1024})
	if err != nil {
		t.Fatal(err)
	}
	defer w.Abort()
	if _, err := w.Write(bytes.Repeat([]byte{'x'}, 2048)); err != nil {
		t.Fatal(err)
	}
	if err := w.Close(); err != nil {
		t.Fatal(err)
	}
	return wire.Bytes()
}

func assertStreamVerified(t *testing.T, r *cascade.StreamReader, src *observedStreamSource, want error) {
	t.Helper()
	if r.Complete() || src.reads != 0 {
		t.Fatal("Complete must not read or certify an idle source")
	}
	var prefix [1]byte
	if _, err := io.ReadFull(r, prefix[:]); err != nil || prefix[0] != 'x' {
		t.Fatalf("initial ReadFull = %x, %v", prefix, err)
	}
	if err := r.VerifyEnd(); !errors.Is(err, want) {
		t.Fatalf("VerifyEnd = %v, want %v", err, want)
	}
	assertStreamClosed(t, r, src, want)
}

func assertStreamClosed(t *testing.T, r *cascade.StreamReader, src *observedStreamSource, want error) {
	t.Helper()
	reads := src.reads
	if r.Complete() != (want == nil) || src.reads != reads {
		t.Fatal("Complete disagrees with verification or performed I/O")
	}
	for range 2 {
		if err := r.Close(); !errors.Is(err, want) || src.reads != reads {
			t.Fatalf("Close = %v, want %v without further I/O", err, want)
		}
	}
}
