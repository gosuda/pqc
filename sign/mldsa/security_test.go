package mldsa

import (
	"testing"

	"gosuda.org/pqc"
)

func TestSecurity(t *testing.T) {
	wantFIPS := pqc.FIPSNone
	if stdMLDSAAvailable {
		wantFIPS = pqc.FIPSOnly
	}
	cases := []struct {
		p    Parameters
		cat  pqc.Category
		bits int
	}{
		{MLDSA44(), pqc.Category1, 128},
		{MLDSA65(), pqc.Category3, 192},
		{MLDSA87(), pqc.Category5, 256},
	}
	for _, tc := range cases {
		want := pqc.Security{
			Category:      tc.cat,
			IND:           pqc.INDNone,
			Reject:        pqc.RejectExplicit,
			ClassicalBits: tc.bits,
			ConstantTime:  true,
			FIPS:          wantFIPS,
			Status:        pqc.StatusFinal,
			Assumptions:   pqc.AssumptionStructuredLattice,
			Attrs:         pqc.AttrEUFCMA | pqc.AttrSUFCMA | pqc.AttrBUFF,
		}
		if got := tc.p.Security(); got != want {
			t.Fatalf("%s Security() = %+v, want %+v", tc.p, got, want)
		}
	}
	if (Parameters{}).Security() != (pqc.Security{}) {
		t.Fatal("zero Parameters returned non-zero Security")
	}
}
