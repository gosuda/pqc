package faest_test

import (
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/sign/exp/faest"
)

func TestSecurity(t *testing.T) {
	cases := []struct {
		p    faest.Parameters
		cat  pqc.Category
		bits int
	}{
		{faest.FAEST128f(), pqc.Category1, 128},
		{faest.FAEST128s(), pqc.Category1, 128},
		{faest.FAEST192f(), pqc.Category3, 192},
		{faest.FAEST256f(), pqc.Category5, 256},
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
			Assumptions:   pqc.AssumptionSymmetric,
			Attrs:         pqc.AttrEUFCMA,
		}
		if got := tc.p.Security(); got != want {
			t.Fatalf("%s Security() = %+v, want %+v", tc.p, got, want)
		}
	}
	if (faest.Parameters{}).Security() != (pqc.Security{}) {
		t.Fatal("zero Parameters returned non-zero Security")
	}
}
