package sdith_test

import (
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/sign/exp/sdith"
)

func TestSecurity(t *testing.T) {
	cases := []struct {
		p    sdith.Parameters
		cat  pqc.Category
		bits int
	}{
		{sdith.SDitHL1GF256(), pqc.Category1, 128},
		{sdith.SDitHL3GF256(), pqc.Category3, 192},
		{sdith.SDitHL5GF256(), pqc.Category5, 256},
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
			Assumptions:   pqc.AssumptionCode,
			Attrs:         pqc.AttrEUFCMA,
		}
		if got := tc.p.Security(); got != want {
			t.Fatalf("%s Security() = %+v, want %+v", tc.p, got, want)
		}
	}
	if (sdith.Parameters{}).Security() != (pqc.Security{}) {
		t.Fatal("zero Parameters returned non-zero Security")
	}
}
