// Package streamio finishes library streams without closing the caller's I/O.
package streamio

import (
	"errors"
	"io"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/policy"
)

type aborter interface{ Abort() error }

func abort(stream any, cause error) error {
	if a, ok := stream.(aborter); ok {
		if err := a.Abort(); err != nil {
			return errors.Join(cause, err)
		}
	}
	return cause
}

// Encrypt closes the writer only after reading the complete source.
func Encrypt(w io.WriteCloser, err error, src io.Reader) error {
	if err != nil {
		return err
	}
	if policy.IsNil(src) {
		return abort(w, pqc.ErrInvalidInput)
	}
	if _, err := io.Copy(w, src); err != nil {
		return abort(w, err)
	}
	if err := w.Close(); err != nil {
		return abort(w, err)
	}
	return nil
}

// Decrypt checks the terminal frame and propagates output failures.
func Decrypt(dst io.Writer, r io.ReadCloser, err error) error {
	if err != nil {
		return err
	}
	if policy.IsNil(r) || policy.IsNil(dst) {
		return abort(r, pqc.ErrInvalidInput)
	}
	if _, err := io.Copy(dst, r); err != nil {
		return abort(r, err)
	}
	return r.Close()
}

// Commit publishes output once after complete authentication, or aborts on failure.
func Commit(dst pqc.CommitWriter, open func() (io.ReadCloser, error)) error {
	if policy.IsNil(dst) {
		return pqc.ErrInvalidInput
	}
	r, err := open()
	if err = Decrypt(dst, r, err); err == nil {
		err = dst.Commit()
	}
	if err != nil {
		return abort(dst, err)
	}
	return nil
}
