package slhdsa_test

import (
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/sign/slhdsa"
)

func TestSecurity(t *testing.T) {
	cases := []struct {
		p    slhdsa.Parameters
		cat  pqc.Category
		bits int
	}{
		{slhdsa.SLHDSASHA2_128s(), pqc.Category1, 128},
		{slhdsa.SLHDSASHA2_128f(), pqc.Category1, 128},
		{slhdsa.SLHDSASHAKE_128s(), pqc.Category1, 128},
		{slhdsa.SLHDSASHAKE_128f(), pqc.Category1, 128},
		{slhdsa.SLHDSASHA2_192s(), pqc.Category3, 192},
		{slhdsa.SLHDSASHA2_192f(), pqc.Category3, 192},
		{slhdsa.SLHDSASHAKE_192s(), pqc.Category3, 192},
		{slhdsa.SLHDSASHAKE_192f(), pqc.Category3, 192},
		{slhdsa.SLHDSASHA2_256s(), pqc.Category5, 256},
		{slhdsa.SLHDSASHA2_256f(), pqc.Category5, 256},
		{slhdsa.SLHDSASHAKE_256s(), pqc.Category5, 256},
		{slhdsa.SLHDSASHAKE_256f(), pqc.Category5, 256},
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
			Attrs:         pqc.AttrEUFCMA | pqc.AttrSUFCMA | pqc.AttrBUFF,
		}
		if got := tc.p.Security(); got != want {
			t.Fatalf("%s Security() = %+v, want %+v", tc.p, got, want)
		}
	}
	if (slhdsa.Parameters{}).Security() != (pqc.Security{}) {
		t.Fatal("zero Parameters returned non-zero Security")
	}
}
