package ed448_test

import (
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/curve/ed448"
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
		Attrs:         pqc.AttrEUFCMA | pqc.AttrSUFCMA,
	}
	if got := ed448.Security(); got != want {
		t.Fatalf("ed448.Security() = %+v, want %+v", got, want)
	}
}
