package decaf448_test

import (
	"crypto/fips140"
	"errors"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/curve/decaf448"
)

type scalarProvider struct{ requests int }

func (p *scalarProvider) GenerateRandom(dst []byte) error {
	p.requests++
	clear(dst)
	if p.requests == 2 {
		dst[0] = 1
	}
	return nil
}

func TestGenerateScalarWithRNGRejectsZero(t *testing.T) {
	p := new(scalarProvider)
	s, err := decaf448.GenerateScalarWithRNG(p)
	if fips140.Enforced() {
		if s != nil || !errors.Is(err, pqc.ErrPolicyViolation) || p.requests != 0 {
			t.Fatalf("strict policy: scalar=%v err=%v requests=%d", s != nil, err, p.requests)
		}
		return
	}
	if err != nil || p.requests != 2 {
		t.Fatalf("scalar generation: err=%v requests=%d", err, p.requests)
	}
	defer s.Destroy()
	var wide [decaf448.WideSeedLen]byte
	wide[0] = 1
	want, err := decaf448.NewScalarFromUniformBytes(wide[:])
	if err != nil {
		t.Fatal(err)
	}
	defer want.Destroy()
	if got := s.BasePublicKey().Bytes(); got != want.BasePublicKey().Bytes() {
		t.Fatal("generated scalar differs from wide reduction of the second input")
	}
}
