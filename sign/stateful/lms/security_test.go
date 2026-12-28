package lms_test

import (
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/sign/stateful/lms"
)

func TestSecurity(t *testing.T) {
	cases := []struct {
		p    lms.Parameters
		cat  pqc.Category
		bits int
	}{
		{lms.LMSSHA256M32H5W8(), pqc.Category5, 256},
		{lms.LMSSHA256M32H10W4(), pqc.Category5, 256},
		{lms.LMSSHAKE256M32H5W4(), pqc.Category5, 256},
		{lms.LMSSHA256M24H5W8(), pqc.Category3, 192},
		{lms.HSS2LevelSHA256M32H5W8(), pqc.Category5, 256},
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
	if (lms.Parameters{}).Security() != (pqc.Security{}) {
		t.Fatal("zero Parameters returned non-zero Security")
	}
}
