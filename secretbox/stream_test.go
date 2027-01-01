package secretbox_test

import (
	"bytes"
	"errors"
	"fmt"
	"io"
	"strings"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/secretbox"
)

func ExampleStreamReader_VerifyEnd() {
	key, err := secretbox.GenerateKey()
	if err != nil {
		panic(err)
	}
	defer key.Destroy()
	var dst bytes.Buffer
	if err := key.EncryptTo(&dst, strings.NewReader("one complete record"), nil); err != nil {
		panic(err)
	}
	open := func() *secretbox.StreamReader {
		r, err := key.NewReader(bytes.NewReader(dst.Bytes()), nil)
		if err != nil {
			panic(err)
		}
		return r
	}
	fmt.Println(errors.Is(open().Close(), pqc.ErrStreamIncomplete))
	r := open()
	defer r.Abort()
	if err := r.VerifyEnd(); err != nil {
		panic(err)
	}
	fmt.Println(r.Complete(), r.Close())
	// Output:
	// true
	// true <nil>
}

func TestStreamVerificationResults(t *testing.T) {
	key := newStreamTestKey(t)
	var wire bytes.Buffer
	if err := key.EncryptTo(&wire, strings.NewReader("read a prefix"), nil); err != nil {
		t.Fatal(err)
	}
	raw := wire.Bytes()
	t.Run("close without reading", func(t *testing.T) {
		src := bytes.NewReader(raw)
		r := openStream(t, key, src)
		remaining := src.Len()
		if err := r.Abort(); err != nil {
			t.Fatal(err)
		}
		if err := r.Close(); !errors.Is(err, pqc.ErrStreamIncomplete) || src.Len() != remaining || r.Complete() {
			t.Fatalf("after Abort: Close = %v, remaining = %d, complete = %t", err, src.Len(), r.Complete())
		}
	})
	t.Run("final plaintext buffered", func(t *testing.T) {
		r := openStream(t, key, bytes.NewReader(raw))
		var first [1]byte
		if n, err := r.Read(first[:]); n != 1 || err != nil || first[0] != 'r' || !r.Complete() {
			t.Fatalf("first read = %d, %v, complete = %t", n, err, r.Complete())
		}
		if err := r.Close(); err != nil {
			t.Fatal(err)
		}
	})
	for name, input := range map[string][]byte{
		"truncated": raw[:len(raw)-1],
		"trailing":  append(bytes.Clone(raw), 0),
	} {
		t.Run(name, func(t *testing.T) {
			r := openStream(t, key, bytes.NewReader(input))
			err := r.VerifyEnd()
			if err == nil || errors.Is(err, pqc.ErrStreamIncomplete) || r.Complete() {
				t.Fatalf("VerifyEnd = %v, complete = %t", err, r.Complete())
			}
			if closeErr := r.Close(); !errors.Is(closeErr, err) {
				t.Fatalf("Close = %v, want %v", closeErr, err)
			}
		})
	}
}

func newStreamTestKey(t *testing.T) *secretbox.Key {
	t.Helper()
	key, err := secretbox.GenerateKey()
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(key.Destroy)
	return key
}

func openStream(t *testing.T, key *secretbox.Key, src io.Reader) *secretbox.StreamReader {
	t.Helper()
	r, err := key.NewReaderWithConfig(src, nil, secretbox.ReaderConfig{})
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { _ = r.Abort() })
	return r
}

type commitDestination struct {
	bytes.Buffer
	published string
	commitErr error
	abortErr  error
	commits   int
	aborts    int
}

func (d *commitDestination) Commit() error {
	d.commits++
	if d.commitErr != nil {
		return d.commitErr
	}
	d.published = d.String()
	return nil
}

func (d *commitDestination) Abort() error {
	d.aborts++
	d.Reset()
	return d.abortErr
}

func TestCommitWaitsForStreamBoundary(t *testing.T) {
	key := newStreamTestKey(t)
	msg := strings.Repeat("m", 2050)
	var wire bytes.Buffer
	if err := key.EncryptToWithConfig(&wire, strings.NewReader(msg), nil, secretbox.WriterConfig{ChunkSize: 1024}); err != nil {
		t.Fatal(err)
	}
	data := wire.Bytes()
	t.Run("complete", func(t *testing.T) {
		dst := &commitDestination{}
		err := key.DecryptAndCommitWithConfig(dst, bytes.NewReader(data), nil, secretbox.ReaderConfig{MaxChunkSize: 1024})
		if err != nil || dst.commits != 1 || dst.aborts != 0 || dst.published != msg {
			t.Fatalf("DecryptAndCommit: %v, commits = %d, aborts = %d", err, dst.commits, dst.aborts)
		}
	})
	t.Run("truncated after plaintext", func(t *testing.T) {
		dst := &commitDestination{}
		err := key.DecryptAndCommit(dst, bytes.NewReader(data[:len(data)-1]), nil)
		if err == nil || dst.commits != 0 || dst.aborts != 1 || dst.published != "" || dst.Len() != 0 {
			t.Fatalf("DecryptAndCommit: %v, commits = %d, aborts = %d", err, dst.commits, dst.aborts)
		}
	})
	t.Run("commit failure", func(t *testing.T) {
		dst := &commitDestination{commitErr: errors.New("commit"), abortErr: errors.New("abort")}
		err := key.DecryptAndCommit(dst, bytes.NewReader(data), nil)
		if !errors.Is(err, dst.commitErr) || !errors.Is(err, dst.abortErr) || dst.commits != 1 || dst.aborts != 1 || dst.published != "" {
			t.Fatalf("DecryptAndCommit: %v, commits = %d, aborts = %d", err, dst.commits, dst.aborts)
		}
	})
}

type readerFailure struct{ err error }

func (r readerFailure) Read(p []byte) (int, error) {
	return copy(p, "unusable input"), r.err
}

func TestEncryptToAbortsOnSourceError(t *testing.T) {
	key := newStreamTestKey(t)
	srcErr := errors.New("source failed")
	var wire bytes.Buffer
	if err := key.EncryptTo(&wire, readerFailure{srcErr}, nil); !errors.Is(err, srcErr) {
		t.Fatalf("EncryptTo = %v, want %v", err, srcErr)
	}
	r := openStream(t, key, &wire)
	if err := r.VerifyEnd(); err == nil || r.Complete() {
		t.Fatalf("source failure produced a complete stream: %v", err)
	}
}

type onFirstRead struct {
	io.Reader
	onRead func()
}

func (r *onFirstRead) Read(p []byte) (int, error) {
	if r.onRead != nil {
		r.onRead()
		r.onRead = nil
	}
	return r.Reader.Read(p)
}

func TestStreamReaderSnapshotSurvivesKeyDestroy(t *testing.T) {
	key := newStreamTestKey(t)
	var wire bytes.Buffer
	if err := key.EncryptTo(&wire, strings.NewReader("message"), nil); err != nil {
		t.Fatal(err)
	}
	src := &onFirstRead{Reader: bytes.NewReader(wire.Bytes()), onRead: key.Destroy}
	var dst bytes.Buffer
	if err := key.DecryptTo(&dst, src, nil); err != nil || dst.String() != "message" {
		t.Fatalf("DecryptTo with key destroyed after snapshot: %v, got %q", err, dst.String())
	}
	unread := bytes.NewReader(wire.Bytes())
	if _, err := key.NewReader(unread, nil); !errors.Is(err, pqc.ErrKeyDestroyed) || unread.Len() != wire.Len() {
		t.Fatalf("NewReader after Destroy: %v, read %d bytes", err, wire.Len()-unread.Len())
	}
}

func TestStreamSettingsValidationBeforeIO(t *testing.T) {
	key := newStreamTestKey(t)
	var wire bytes.Buffer
	if _, err := key.NewWriterWithConfig(&wire, nil, secretbox.WriterConfig{ChunkSize: -1}); !errors.Is(err, pqc.ErrInvalidInput) || wire.Len() != 0 {
		t.Fatalf("invalid writer config: %v, wrote %d bytes", err, wire.Len())
	}
	if err := key.EncryptToWithConfig(&wire, strings.NewReader("message"), nil, secretbox.WriterConfig{}); err != nil {
		t.Fatal(err)
	}
	src := bytes.NewReader(wire.Bytes())
	var dst bytes.Buffer
	if _, err := key.NewReaderWithConfig(src, nil, secretbox.ReaderConfig{MaxChunkSize: -1}); !errors.Is(err, pqc.ErrInvalidInput) || src.Len() != wire.Len() {
		t.Fatalf("invalid reader config: %v, read %d bytes", err, wire.Len()-src.Len())
	}
	if err := key.DecryptTo(&dst, src, nil); err != nil || dst.String() != "message" {
		t.Fatalf("DecryptTo = %v, got %q", err, dst.String())
	}
}

func TestTypedNilStreams(t *testing.T) {
	key := newStreamTestKey(t)
	var missing *bytes.Buffer
	var destination bytes.Buffer
	if err := key.EncryptTo(&destination, missing, nil); !errors.Is(err, pqc.ErrInvalidInput) || destination.Len() != 0 {
		t.Fatalf("nil reader: %v", err)
	}
	if _, err := key.NewWriter(missing, nil); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("nil writer: %v", err)
	}
	source := bytes.NewBufferString("untouched")
	if err := key.DecryptTo(missing, source, nil); !errors.Is(err, pqc.ErrInvalidInput) || source.String() != "untouched" {
		t.Fatalf("nil destination: %v", err)
	}
	if err := new(secretbox.StreamReader).Close(); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("zero reader: %v", err)
	}
}
