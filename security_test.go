package pqc_test

import (
	"testing"

	"gosuda.org/pqc"
)

func TestSecurityMeets(t *testing.T) {
	cats := []pqc.Category{pqc.CategoryNone, pqc.Category1, pqc.Category3, pqc.Category5}
	for i, c := range cats {
		s := pqc.Security{Category: c}
		for j, req := range cats {
			want := i >= j
			if got := s.Meets(req); got != want {
				t.Errorf("Category(%d).Meets(%d) = %v, want %v", c, req, got, want)
			}
		}
	}
}

func TestSecurityHas(t *testing.T) {
	s := pqc.Security{
		Attrs: pqc.AttrINTCTXT | pqc.AttrCMT4 | pqc.AttrEUFCMA | pqc.AttrSUFCMA,
	}
	if !s.Has(0) {
		t.Error("Has(0) = false, want true")
	}
	if !s.Has(pqc.AttrINTCTXT) {
		t.Error("Has(AttrINTCTXT) = false, want true")
	}
	if !s.Has(pqc.AttrINTCTXT | pqc.AttrCMT4) {
		t.Error("Has(AttrINTCTXT|AttrCMT4) = false, want true")
	}
	if s.Has(pqc.AttrINTCTXT | pqc.AttrMRAE) {
		t.Error("Has(AttrINTCTXT|AttrMRAE) = true, want false")
	}
	if s.Has(pqc.AttrStateful) {
		t.Error("Has(AttrStateful) = true, want false")
	}
}

func TestSecurityIsFIPS(t *testing.T) {
	cases := []struct {
		mode pqc.FIPSMode
		want bool
	}{
		{pqc.FIPSNone, false},
		{pqc.FIPSHybrid, false},
		{pqc.FIPSDelegated, true},
		{pqc.FIPSOnly, true},
	}
	for _, tc := range cases {
		s := pqc.Security{FIPS: tc.mode}
		if got := s.IsFIPS(); got != tc.want {
			t.Errorf("FIPSMode(%d).IsFIPS() = %v, want %v", tc.mode, got, tc.want)
		}
	}
}

func TestSecurityBitmaskDistinctness(t *testing.T) {
	assumptions := []pqc.Assumption{
		pqc.AssumptionECC,
		pqc.AssumptionStructuredLattice,
		pqc.AssumptionUnstructuredLattice,
		pqc.AssumptionCode,
		pqc.AssumptionHash,
		pqc.AssumptionSymmetric,
		pqc.AssumptionMultivariate,
	}
	var seenA pqc.Assumption
	for i, a := range assumptions {
		if a == 0 || a&(a-1) != 0 {
			t.Fatalf("assumptions[%d] = %#x is not a single bit", i, a)
		}
		if seenA&a != 0 {
			t.Fatalf("assumptions[%d] = %#x collides with earlier flag", i, a)
		}
		seenA |= a
	}

	attrs := []pqc.Attr{
		pqc.AttrINTCTXT,
		pqc.AttrINDDollar,
		pqc.AttrCMT4,
		pqc.AttrSessionCommit,
		pqc.AttrMRAE,
		pqc.AttrDAE,
		pqc.AttrOAE2,
		pqc.AttrForwardSecrecy,
		pqc.AttrPCS,
		pqc.AttrPAKE,
		pqc.AttrEUFCMA,
		pqc.AttrSUFCMA,
		pqc.AttrBUFF,
		pqc.AttrDeniable,
		pqc.AttrKCIResistant,
		pqc.AttrZeroDFR,
		pqc.AttrHonBindKCT,
		pqc.AttrHonBindKPK,
		pqc.AttrMalBindKCT,
		pqc.AttrStateful,
	}
	var seenAttr pqc.Attr
	for i, a := range attrs {
		if a == 0 || a&(a-1) != 0 {
			t.Fatalf("attrs[%d] = %#x is not a single bit", i, a)
		}
		if seenAttr&a != 0 {
			t.Fatalf("attrs[%d] = %#x collides with earlier flag", i, a)
		}
		seenAttr |= a
	}
}

func TestSecurityImplicationInvariants(t *testing.T) {
	checkImplication := func(s pqc.Security) bool {
		if s.Has(pqc.AttrSUFCMA) && !s.Has(pqc.AttrEUFCMA) {
			return false
		}
		if s.Has(pqc.AttrMalBindKCT) && !s.Has(pqc.AttrHonBindKCT) {
			return false
		}
		return true
	}

	valid := []pqc.Security{
		{Attrs: pqc.AttrEUFCMA | pqc.AttrSUFCMA},
		{Attrs: pqc.AttrHonBindKCT | pqc.AttrMalBindKCT},
		{Attrs: pqc.AttrEUFCMA | pqc.AttrHonBindKCT},
	}
	for i, s := range valid {
		if !checkImplication(s) {
			t.Errorf("valid[%d] unexpectedly failed implication check", i)
		}
	}
	invalid := []pqc.Security{
		{Attrs: pqc.AttrSUFCMA},
		{Attrs: pqc.AttrMalBindKCT},
	}
	for i, s := range invalid {
		if checkImplication(s) {
			t.Errorf("invalid[%d] unexpectedly passed implication check", i)
		}
	}
}
