package xmss_test

import (
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/sign/stateful/xmss"
)

func TestSecurity(t *testing.T) {
	cases := []struct {
		p    xmss.Parameters
		cat  pqc.Category
		bits int
	}{
		{xmss.XMSSSHA2_10_256(), pqc.Category5, 256},
		{xmss.XMSSSHAKE_10_256(), pqc.Category1, 128},
		{xmss.XMSSSHAKE256_10_256(), pqc.Category5, 256},
		{xmss.XMSSMTSHA2_20_4_256(), pqc.Category5, 256},
		{xmss.XMSSMTSHAKE256_20_4_256(), pqc.Category5, 256},
	}
	for _, tc := range cases {
		want := pqc.Security{
			Category:      tc.cat,
			IND:           pqc.INDNone,
			Reject:        pqc.RejectExplicit,
			ClassicalBits: tc.bits,
			ConstantTime:  true,
			FIPS:          pqc.FIPSNone,
			Status:        pqc.StatusFinal,
			Assumptions:   pqc.AssumptionHash,
			Attrs:         pqc.AttrEUFCMA | pqc.AttrStateful,
		}
		if got := tc.p.Security(); got != want {
			t.Fatalf("%s Security() = %+v, want %+v", tc.p, got, want)
		}
	}
	if (xmss.Parameters{}).Security() != (pqc.Security{}) {
		t.Fatal("zero Parameters returned non-zero Security")
	}
}
