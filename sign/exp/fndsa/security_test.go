package fndsa_test

import (
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/sign/exp/fndsa"
)

func TestSecurity(t *testing.T) {
	cases := []struct {
		p    fndsa.Parameters
		cat  pqc.Category
		bits int
	}{
		{fndsa.FNDSA512(), pqc.Category1, 128},
		{fndsa.FNDSA1024(), pqc.Category5, 256},
	}
	for _, tc := range cases {
		want := pqc.Security{
			Category:      tc.cat,
			IND:           pqc.INDNone,
			Reject:        pqc.RejectExplicit,
			ClassicalBits: tc.bits,
			ConstantTime:  false,
			FIPS:          pqc.FIPSNone,
			Status:        pqc.StatusExperimental,
			Assumptions:   pqc.AssumptionStructuredLattice,
			Attrs:         pqc.AttrEUFCMA,
		}
		if got := tc.p.Security(); got != want {
			t.Fatalf("%s Security() = %+v, want %+v", tc.p, got, want)
		}
	}
	if (fndsa.Parameters{}).Security() != (pqc.Security{}) {
		t.Fatal("zero Parameters returned non-zero Security")
	}
}
