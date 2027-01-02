package mldsaed448_test

import (
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/sign/hybrid/mldsaed448"
	"gosuda.org/pqc/sign/mldsa"
)

func TestSecurity(t *testing.T) {
	wantFIPS := pqc.FIPSNone
	if mldsa.MLDSA87().Security().FIPS == pqc.FIPSDelegated {
		wantFIPS = pqc.FIPSHybrid
	}
	want := pqc.Security{
		Category:      pqc.Category5,
		IND:           pqc.INDNone,
		Reject:        pqc.RejectExplicit,
		ClassicalBits: 224,
		ConstantTime:  true,
		FIPS:          wantFIPS,
		Status:        pqc.StatusFinal,
		Assumptions:   pqc.AssumptionECC | pqc.AssumptionStructuredLattice,
		Attrs:         pqc.AttrEUFCMA | pqc.AttrSUFCMA | pqc.AttrBUFF,
	}
	if got := mldsaed448.Security(); got != want {
		t.Fatalf("Security() = %+v, want %+v", got, want)
	}
}
