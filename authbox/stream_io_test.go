package authbox_test

import (
	"bytes"
	"errors"
	"io"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/authbox"
)

func TestBorrowedSignerDuringStream(t *testing.T) {
	t.Run("direct", func(t *testing.T) { checkStreamSigner(t, false) })
	t.Run("delegated", func(t *testing.T) { checkStreamSigner(t, true) })
}

func checkStreamSigner(t *testing.T, delegated bool) {
	t.Helper()
	fx := newAuthCopyFixture(t)
	vk := fx.alice.VerifyKey()
	var dst bytes.Buffer
	cfg := authbox.WriterConfig{EphemeralDelegate: delegated}
	support := fx.alice.Support(pqc.OpNewWriter)
	w, err := fx.alice.NewWriterToWithConfig(&dst, fx.bob.PublicKey(), fx.aad, cfg)
	if !support.Allowed || err != nil {
		t.Fatalf("writer support=%+v, open=%v", support, err)
	}
	if _, err := w.Write(fx.msg); err != nil {
		t.Fatal(err)
	}
	fx.alice.Destroy()
	err = w.Close()
	if !delegated {
		if !errors.Is(err, pqc.ErrKeyDestroyed) {
			t.Fatalf("direct signature after destruction: %v", err)
		}
		return
	}
	if err != nil {
		t.Fatal(err)
	}
	var got bytes.Buffer
	if err := fx.bob.DecryptTo(&got, vk, &dst, fx.aad); err != nil || !bytes.Equal(got.Bytes(), fx.msg) {
		t.Fatalf("delegated stream lost its independent key: %v", err)
	}
}

func TestStreamCompletionWithPendingPlaintext(t *testing.T) {
	fx := newAuthCopyFixture(t)
	raw := writeAuthStreamWithConfig(t, fx, authbox.WriterConfig{EphemeralDelegate: true})
	src := bytes.NewReader(raw)
	r, err := fx.bob.NewReaderFrom(src, fx.alice.VerifyKey(), fx.aad)
	if err != nil {
		t.Fatal(err)
	}
	defer r.Abort()
	remaining := src.Len()
	if n, err := r.Read(nil); n != 0 || err != nil {
		t.Fatalf("empty Read = (%d, %v)", n, err)
	}
	if src.Len() != remaining || r.Complete() {
		t.Fatal("empty Read consumed input or completed verification")
	}
	verifyPendingFinal(t, r, fx.msg[0])
}

func verifyPendingFinal(t *testing.T, r *authbox.StreamReader, want byte) {
	t.Helper()
	var first [1]byte
	if n, err := r.Read(first[:]); n != 1 || err != nil || first[0] != want || !r.Complete() {
		t.Fatalf("partial Read of a verified Final: (%d, %v), complete=%v", n, err, r.Complete())
	}
	verifyDiscardAndClose(t, r, first[:])
}

func verifyDiscardAndClose(t *testing.T, r *authbox.StreamReader, buf []byte) {
	t.Helper()
	if err := r.VerifyEnd(); err != nil {
		t.Fatal(err)
	}
	if n, err := r.Read(buf); n != 0 || !errors.Is(err, io.EOF) {
		t.Fatalf("VerifyEnd did not discard unread plaintext: (%d, %v)", n, err)
	}
	_ = r.Abort()
	if err := r.Close(); err != nil {
		t.Fatalf("Abort changed successful verification: %v", err)
	}
	if !r.Complete() {
		t.Fatal("Abort cleared completion")
	}
}

func TestStreamAbortAndSourceErrorDoNotWriteFinal(t *testing.T) {
	fx := newAuthCopyFixture(t)
	var dst bytes.Buffer
	w, err := fx.alice.NewWriterTo(&dst, fx.bob.PublicKey(), fx.aad)
	if err != nil {
		t.Fatal(err)
	}
	remaining := dst.Len()
	if _, err := w.Write(fx.msg); err != nil {
		t.Fatal(err)
	}
	if err := w.Abort(); err != nil {
		t.Fatal(err)
	}
	if err := w.Close(); !errors.Is(err, pqc.ErrClosed) || dst.Len() != remaining {
		t.Fatalf("Close after abort: got %v, wrote %d additional bytes", err, dst.Len()-remaining)
	}
	srcErr := errors.New("source failure")
	src := &authErrAfterHeaderReader{hdr: fx.msg, err: srcErr}
	dst.Reset()
	if err := fx.alice.EncryptTo(&dst, fx.bob.PublicKey(), src, fx.aad); !errors.Is(err, srcErr) {
		t.Fatalf("EncryptTo returned %v, want %v", err, srcErr)
	}
	if err := fx.bob.DecryptTo(io.Discard, fx.alice.VerifyKey(), &dst, fx.aad); !errors.Is(err, pqc.ErrTruncatedStream) {
		t.Fatalf("decrypt after source error = %v, want ErrTruncatedStream", err)
	}
}

type authCommitSink struct {
	pending, published  bytes.Buffer
	commitErr, abortErr error
	commits, aborts     int
}

func (s *authCommitSink) Write(p []byte) (int, error) { return s.pending.Write(p) }

func (s *authCommitSink) Commit() error {
	s.commits++
	if s.commitErr != nil {
		return s.commitErr
	}
	_, _ = s.pending.WriteTo(&s.published)
	return nil
}

func (s *authCommitSink) Abort() error {
	s.aborts++
	s.pending.Reset()
	return s.abortErr
}

func TestStreamCommitAfterVerifiedBoundary(t *testing.T) {
	fx := newAuthCopyFixture(t)
	vk := fx.alice.VerifyKey()
	var dst bytes.Buffer
	cfg := authbox.WriterConfig{ChunkSize: 65536, EphemeralDelegate: true}
	if err := fx.alice.WithRecipient(fx.bob.PublicKey()).EncryptToWithConfig(&dst, bytes.NewReader(fx.msg), fx.aad, cfg); err != nil {
		t.Fatal(err)
	}
	full := dst.Bytes()
	withTrailing := append(bytes.Clone(full), 0)
	commitErr, abortErr := errors.New("commit error"), errors.New("abort error")
	cases := []struct {
		name                string
		raw                 []byte
		commitErr, abortErr error
		want                error
		commits, aborts     int
	}{
		{name: "valid", raw: full, commits: 1},
		{name: "invalid header", raw: full[:1], abortErr: abortErr, want: pqc.ErrTruncatedStream, aborts: 1},
		{name: "trailing byte", raw: withTrailing, abortErr: abortErr, want: pqc.ErrTrailingData, aborts: 1},
		{name: "commit fails", raw: full, commitErr: commitErr, abortErr: abortErr, want: commitErr, commits: 1, aborts: 1},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			sink := &authCommitSink{commitErr: tc.commitErr, abortErr: tc.abortErr}
			err := fx.bob.WithSender(vk).DecryptAndCommitWithConfig(sink, bytes.NewReader(tc.raw), fx.aad, authbox.ReaderConfig{MaxChunkSize: 65536})
			if !errors.Is(err, tc.want) || (tc.abortErr != nil && !errors.Is(err, tc.abortErr)) {
				t.Fatalf("DecryptAndCommit = %v, want errors %v and %v", err, tc.want, tc.abortErr)
			}
			if sink.commits != tc.commits || sink.aborts != tc.aborts {
				t.Fatalf("commit/abort = %d/%d, want %d/%d", sink.commits, sink.aborts, tc.commits, tc.aborts)
			}
			checkAuthCommitPlaintext(t, sink, fx.msg, tc.want == nil)
		})
	}
}

func checkAuthCommitPlaintext(t *testing.T, sink *authCommitSink, msg []byte, committed bool) {
	t.Helper()
	if committed {
		if !bytes.Equal(sink.published.Bytes(), msg) {
			t.Fatal("successful commit did not publish the plaintext")
		}
	} else if sink.published.Len() != 0 || sink.pending.Len() != 0 {
		t.Fatal("failed decrypt or commit left plaintext in the sink")
	}
}

func newAuthCopyFixture(t *testing.T) authReaderConfigFixture {
	t.Helper()
	alice, err := authbox.GenerateSigningKey()
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(alice.Destroy)
	bob, err := authbox.GenerateRecipientKey()
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(bob.Destroy)
	return authReaderConfigFixture{alice: alice, bob: bob, aad: []byte("copy/AAD"), msg: []byte("verify the whole stream")}
}
