package x448_test

import (
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/curve/x448"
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
	}
	if got := x448.Security(); got != want {
		t.Fatalf("x448.Security() = %+v, want %+v", got, want)
	}
}
