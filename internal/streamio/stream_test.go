package streamio_test

import (
	"bytes"
	"errors"
	"io"
	"testing"
	"testing/iotest"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/streamio"
)

type destination struct {
	bytes.Buffer
	abortErr, commitErr error
	aborts, commits     int
}

func (d *destination) Abort() error  { d.aborts++; d.Reset(); return d.abortErr }
func (d *destination) Close() error  { return d.Commit() }
func (d *destination) Commit() error { d.commits++; return d.commitErr }

func TestNilCommitDoesNotOpen(t *testing.T) {
	var dst *destination
	err := streamio.Commit(dst, func() (io.ReadCloser, error) {
		t.Fatal("opened stream before checking destination")
		return nil, io.ErrUnexpectedEOF
	})
	if !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatal(err)
	}
}

func TestCommit(t *testing.T) {
	for _, fail := range []string{"open", "read", "commit", "none"} {
		t.Run(fail, func(t *testing.T) {
			var dst destination
			dst.abortErr = io.ErrShortWrite
			if fail == "commit" {
				dst.commitErr = io.ErrUnexpectedEOF
			}
			err := streamio.Commit(&dst, func() (io.ReadCloser, error) {
				if fail == "open" {
					return nil, io.ErrUnexpectedEOF
				}
				var r io.Reader = bytes.NewBufferString("data")
				if fail == "read" {
					r = io.MultiReader(r, iotest.ErrReader(io.ErrUnexpectedEOF))
				}
				return io.NopCloser(r), nil
			})
			if fail == "none" {
				if err != nil || dst.commits != 1 || dst.aborts != 0 || dst.String() != "data" {
					t.Fatalf("unexpected publish: %v", err)
				}
				return
			}
			checkFailure(t, &dst, err, fail == "commit")
		})
	}
}

func TestSourceFailureNeverFinalizes(t *testing.T) {
	var w destination
	err := streamio.Encrypt(&w, nil, io.MultiReader(bytes.NewBufferString("partial"), iotest.ErrReader(io.ErrUnexpectedEOF)))
	if !errors.Is(err, io.ErrUnexpectedEOF) || w.commits != 0 || w.aborts != 1 {
		t.Fatalf("incomplete stream: %v", err)
	}
}

func checkFailure(t *testing.T, dst *destination, err error, commit bool) {
	t.Helper()
	if !errors.Is(err, io.ErrUnexpectedEOF) || !errors.Is(err, io.ErrShortWrite) || dst.aborts != 1 || dst.Len() != 0 {
		t.Fatalf("aborted output: %v", err)
	}
	want := 0
	if commit {
		want = 1
	}
	if dst.commits != want {
		t.Fatalf("commit count: %d", dst.commits)
	}
}
