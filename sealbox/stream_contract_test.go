package sealbox_test

import (
	"bytes"
	"encoding"
	"errors"
	"io"
	"reflect"
	"strings"
	"testing"
	"testing/iotest"

	"gosuda.org/pqc"
	"gosuda.org/pqc/sealbox"
)

func TestPrivateKeyRequiresExplicitBinaryExport(t *testing.T) {
	for _, typ := range []reflect.Type{reflect.TypeFor[sealbox.PrivateKey](), reflect.TypeFor[*sealbox.PrivateKey]()} {
		if typ.Implements(reflect.TypeFor[encoding.BinaryMarshaler]()) || typ.Implements(reflect.TypeFor[encoding.BinaryAppender]()) {
			t.Errorf("%v permits automatic export", typ)
		}
	}
}

func TestSealBoxReaderRejectsTrailingBytes(t *testing.T) {
	sk, err := sealbox.GenerateKey()
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	wire, _ := writeSealStreamPayload(t, sk.PublicKey(), nil)
	src := io.MultiReader(bytes.NewReader(wire), strings.NewReader("x"))
	r, err := sk.NewReader(src, nil)
	if err != nil {
		t.Fatal(err)
	}
	if err := r.VerifyEnd(); !errors.Is(err, pqc.ErrTrailingData) || r.Complete() {
		t.Fatalf("trailing data: %v", err)
	}
	if err := r.Close(); !errors.Is(err, pqc.ErrTrailingData) {
		t.Fatal(err)
	}
}

func TestSealBoxReaderCompletion(t *testing.T) {
	sk, err := sealbox.GenerateKey()
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	wire, _ := writeSealStreamPayload(t, sk.PublicKey(), nil)
	for _, tc := range []struct {
		name     string
		end      func(*sealbox.StreamReader) error
		endErr   error
		closeErr error
	}{
		{"close", (*sealbox.StreamReader).Close, pqc.ErrStreamIncomplete, pqc.ErrStreamIncomplete},
		{"abort", (*sealbox.StreamReader).Abort, nil, pqc.ErrStreamIncomplete},
		{"verify", (*sealbox.StreamReader).VerifyEnd, nil, nil},
	} {
		t.Run(tc.name, func(t *testing.T) {
			src := bytes.NewReader(wire)
			r, err := sk.NewReader(src, nil)
			if err != nil {
				t.Fatal(err)
			}
			defer r.Abort()
			var prefix [1]byte
			if _, err := io.ReadFull(r, prefix[:]); err != nil {
				t.Fatal(err)
			}
			remaining := src.Len()
			if err := tc.end(r); !errors.Is(err, tc.endErr) {
				t.Fatalf("%s = %v, want %v", tc.name, err, tc.endErr)
			}
			if err := r.Close(); !errors.Is(err, tc.closeErr) || r.Complete() != (tc.closeErr == nil) {
				t.Fatalf("Close = %v, Complete = %v; want %v", err, r.Complete(), tc.closeErr)
			}
			if tc.closeErr != nil && src.Len() != remaining {
				t.Fatal("incomplete shutdown consumed source bytes")
			}
			if _, err := r.Read(prefix[:]); !errors.Is(err, pqc.ErrClosed) {
				t.Fatalf("Read after Close = %v, want ErrClosed", err)
			}
		})
	}
}

type pendingDestination struct {
	bytes.Buffer
	published []byte
	commitErr error
	abortErr  error
	commits   int
	aborts    int
}

func (d *pendingDestination) Commit() error {
	d.commits++
	if d.commitErr != nil {
		return d.commitErr
	}
	d.published = bytes.Clone(d.Bytes())
	return nil
}

func (d *pendingDestination) Abort() error {
	d.aborts++
	d.Reset()
	return d.abortErr
}

func TestSealBoxPSKCommit(t *testing.T) {
	sk, err := sealbox.GenerateKey()
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	psk, err := sealbox.GeneratePSK()
	if err != nil {
		t.Fatal(err)
	}
	defer psk.Destroy()
	enc := sk.PublicKey().WithPSK(psk)
	dec := sk.WithPSK(psk)
	msg := strings.Repeat("message", 200)
	aad := []byte("metadata")
	var wire bytes.Buffer
	if err := enc.EncryptToWithConfig(&wire, strings.NewReader(msg), aad, sealbox.WriterConfig{ChunkSize: 1024}); err != nil {
		t.Fatal(err)
	}
	var dst pendingDestination
	if err := dec.DecryptAndCommit(&dst, bytes.NewReader(wire.Bytes()), aad); err != nil {
		t.Fatal(err)
	}
	if string(dst.published) != msg || dst.commits != 1 || dst.aborts != 0 {
		t.Fatal("verified input was not committed once")
	}
	verifySealCommitFailure(t, dec, wire.Bytes(), aad)
	psk.Destroy()
	verifyDestroyedSealPSK(t, enc, dec)
}

func verifyDestroyedSealPSK(t *testing.T, enc sealbox.PSKEncryptor, dec sealbox.PSKDecryptor) {
	t.Helper()
	if err := enc.EncryptTo(io.Discard, strings.NewReader("message"), nil); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("bound encryptor did not observe PSK destruction: %v", err)
	}
	var failed pendingDestination
	if err := dec.DecryptAndCommit(&failed, strings.NewReader("input"), nil); !errors.Is(err, pqc.ErrKeyDestroyed) || failed.aborts != 1 {
		t.Fatalf("bound decryptor did not abort after PSK destruction: %v", err)
	}
}

func TestSealBoxEncryptDoesNotFinalizeSourceError(t *testing.T) {
	sk, err := sealbox.GenerateKey()
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	readErr := errors.New("source failed")
	msg := strings.Repeat("a", 1024) + "partial"
	src := io.MultiReader(strings.NewReader(msg), iotest.ErrReader(readErr))
	var wire bytes.Buffer
	if err := sk.PublicKey().EncryptToWithConfig(&wire, src, nil, sealbox.WriterConfig{ChunkSize: 1024}); !errors.Is(err, readErr) {
		t.Fatalf("EncryptToWithConfig = %v, want %v", err, readErr)
	}
	var out bytes.Buffer
	if err := sk.DecryptTo(&out, &wire, nil); !errors.Is(err, pqc.ErrTruncatedStream) || out.String() != msg[:1024] {
		t.Fatalf("DecryptTo returned %d bytes and %v, want only the completed chunk and ErrTruncatedStream", out.Len(), err)
	}
}

func verifySealCommitFailure(t *testing.T, dec sealbox.PSKDecryptor, wire, aad []byte) {
	t.Helper()
	commitErr := errors.New("commit failed")
	abortErr := errors.New("abort failed")
	for _, tc := range []struct {
		name      string
		wire      []byte
		wantedErr error
		commits   int
	}{
		{"truncated", wire[:len(wire)-1], pqc.ErrTruncatedStream, 0},
		{"commit error", wire, commitErr, 1},
	} {
		t.Run(tc.name, func(t *testing.T) {
			dst := pendingDestination{commitErr: commitErr, abortErr: abortErr}
			err := dec.DecryptAndCommit(&dst, bytes.NewReader(tc.wire), aad)
			if !errors.Is(err, tc.wantedErr) || !errors.Is(err, abortErr) {
				t.Fatalf("DecryptAndCommit = %v, want %v and %v", err, tc.wantedErr, abortErr)
			}
			if dst.commits != tc.commits || dst.aborts != 1 || len(dst.published) != 0 {
				t.Fatalf("failed input published output or was not aborted: commits %d, aborts %d", dst.commits, dst.aborts)
			}
		})
	}
}

func TestUninitializedReaderIsNotVerified(t *testing.T) {
	for _, r := range []*sealbox.StreamReader{nil, {}} {
		if r.Complete() || !errors.Is(r.Close(), pqc.ErrInvalidInput) {
			t.Fatal("uninitialized reader signaled verified output")
		}
	}
}
