package uov_test

import (
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/sign/exp/uov"
)

func TestSecurity(t *testing.T) {
	cases := []struct {
		p    uov.Parameters
		cat  pqc.Category
		bits int
	}{
		{uov.OVIp(), pqc.Category1, 128},
		{uov.OVIs(), pqc.Category1, 128},
		{uov.OVIII(), pqc.Category3, 192},
		{uov.OVV(), pqc.Category5, 256},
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
	if (uov.Parameters{}).Security() != (pqc.Security{}) {
		t.Fatal("zero Parameters returned non-zero Security")
	}
}
