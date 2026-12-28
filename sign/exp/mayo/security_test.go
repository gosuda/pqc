package mayo_test

import (
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/sign/exp/mayo"
)

func TestSecurity(t *testing.T) {
	cases := []struct {
		p    mayo.Parameters
		cat  pqc.Category
		bits int
	}{
		{mayo.MAYO1(), pqc.Category1, 128},
		{mayo.MAYO2(), pqc.Category1, 128},
		{mayo.MAYO3(), pqc.Category3, 192},
		{mayo.MAYO5(), pqc.Category5, 256},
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
			Assumptions:   pqc.AssumptionMultivariate,
			Attrs:         pqc.AttrEUFCMA,
		}
		if got := tc.p.Security(); got != want {
			t.Fatalf("%s Security() = %+v, want %+v", tc.p, got, want)
		}
	}
	if (mayo.Parameters{}).Security() != (pqc.Security{}) {
		t.Fatal("zero Parameters returned non-zero Security")
	}
}
