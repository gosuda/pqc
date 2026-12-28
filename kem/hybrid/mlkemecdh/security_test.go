package mlkemecdh_test

import (
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/kem/hybrid/mlkemecdh"
)

func TestSecurity(t *testing.T) {
	cases := []struct {
		p    mlkemecdh.Parameters
		cat  pqc.Category
		bits int
	}{
		{mlkemecdh.MLKEM768P256(), pqc.Category3, 128},
		{mlkemecdh.MLKEM1024P384(), pqc.Category5, 192},
	}
	for _, tc := range cases {
		want := pqc.Security{
			Category:      tc.cat,
			IND:           pqc.INDCCA2,
			Reject:        pqc.RejectMixed,
			ClassicalBits: tc.bits,
			ConstantTime:  true,
			FIPS:          pqc.FIPSDelegated,
			Status:        pqc.StatusFinal,
			Assumptions:   pqc.AssumptionECC | pqc.AssumptionStructuredLattice,
			Attrs:         pqc.AttrHonBindKCT | pqc.AttrHonBindKPK | pqc.AttrMalBindKCT,
		}
		if got := tc.p.Security(); got != want {
			t.Fatalf("%s Security() = %+v, want %+v", tc.p, got, want)
		}
	}
	if (mlkemecdh.Parameters{}).Security() != (pqc.Security{}) {
		t.Fatal("zero Parameters returned non-zero Security")
	}
}
