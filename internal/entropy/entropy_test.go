package entropy_test

import (
	"bytes"
	"crypto/fips140"
	"crypto/rand"
	"errors"
	"io"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/entropy"
)

type failing struct{ calls int }

func (p *failing) GenerateRandom(b []byte) error {
	p.calls++
	b[0] = 1
	return io.ErrUnexpectedEOF
}

type sliceReader []byte

func (sliceReader) Read([]byte) (int, error) { panic("unexpected read") }

func TestPartialFailure(t *testing.T) {
	var p *failing
	var dst [8]byte
	if err := entropy.Fill(p, dst[:]); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("typed nil: %v", err)
	}
	p = new(failing)
	err := entropy.Fill(p, dst[:])
	if fips140.Enforced() {
		if !errors.Is(err, pqc.ErrPolicyViolation) || p.calls != 0 {
			t.Fatalf("strict: calls=%d err=%v", p.calls, err)
		}
		return
	}
	if p.calls != 1 || !errors.Is(err, io.ErrUnexpectedEOF) || !errors.Is(err, pqc.ErrEntropyUnavailable) || dst != [8]byte{} {
		t.Fatal("did not clear partial output and preserve both causes")
	}
}

func TestReaderPolicy(t *testing.T) {
	for _, r := range []io.Reader{sliceReader{}, new(bytes.Reader), io.LimitReader(rand.Reader, 1)} {
		if !errors.Is(entropy.CheckReader(r), pqc.ErrRandomSourceNotAllowed) {
			t.Fatalf("accepted %T", r)
		}
	}
	if n := testing.AllocsPerRun(100, func() {
		if entropy.CheckReader(rand.Reader) != nil || entropy.CheckReader(nil) != nil {
			t.Fatal("default reader rejected")
		}
	}); n != 0 {
		t.Fatalf("reader check allocated %g times", n)
	}
}
