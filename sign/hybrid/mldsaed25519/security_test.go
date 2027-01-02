package mldsaed25519_test

import (
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/sign/hybrid/mldsaed25519"
	"gosuda.org/pqc/sign/mldsa"
)

func TestSecurity(t *testing.T) {
	wantFIPS := pqc.FIPSNone
	if mldsa.MLDSA65().Security().FIPS == pqc.FIPSDelegated {
		wantFIPS = pqc.FIPSHybrid
	}
	want := pqc.Security{
		Category:      pqc.Category3,
		IND:           pqc.INDNone,
		Reject:        pqc.RejectExplicit,
		ClassicalBits: 128,
		ConstantTime:  true,
		FIPS:          wantFIPS,
		Status:        pqc.StatusFinal,
		Assumptions:   pqc.AssumptionECC | pqc.AssumptionStructuredLattice,
		Attrs:         pqc.AttrEUFCMA | pqc.AttrSUFCMA | pqc.AttrBUFF,
	}
	if got := mldsaed25519.Security(); got != want {
		t.Fatalf("Security() = %+v, want %+v", got, want)
	}
}
