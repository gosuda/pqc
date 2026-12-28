package decaf448_test

import (
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/curve/decaf448"
)

func TestSecurity(t *testing.T) {
	want := pqc.Security{
		Category:      pqc.CategoryNone,
		IND:           pqc.INDNone,
		Reject:        pqc.RejectExplicit,
		ClassicalBits: 224,
		ConstantTime:  true,
		FIPS:          pqc.FIPSNone,
		Status:        pqc.StatusFinal,
		Assumptions:   pqc.AssumptionECC,
		Attrs:         pqc.AttrPAKE,
	}
	if got := decaf448.Security(); got != want {
		t.Fatalf("decaf448.Security() = %+v, want %+v", got, want)
	}
}
