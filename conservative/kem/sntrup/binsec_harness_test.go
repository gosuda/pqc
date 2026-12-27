package sntrup

import "testing"

// binsecSNTRUPRecipCheck is a flat-argument ABIInternal entry point for Binsec/Rel
// verifying relational declassification of sntrup_recip_check.
//
//go:noinline
func binsecSNTRUPRecipCheck(deltaPtr *int32) uint8 {
	if sntrupRecipCheck(*deltaPtr) {
		return 1
	}
	return 0
}

// binsecSNTRUPJumpDivStep is a flat-argument ABIInternal entry point for Binsec/Rel
// verifying constant-time execution of production rqBaseStep over secret polynomial
// state (1928 bytes) and secret delta (4 bytes).
//
//go:noinline
func binsecSNTRUPJumpDivStep(st *rqBaseState, deltaPtr *int32) int32 {
	next := rqBaseStep(fqCfg{q: 4591, m: 239492840, q12: 2295, q12i16: 2295}, st, *deltaPtr)
	*deltaPtr = next
	return next
}

func TestBinsecSNTRUPHarnessAnchor(t *testing.T) {
	z := int32(0)
	nz := int32(5)
	if binsecSNTRUPRecipCheck(&z) != 1 || binsecSNTRUPRecipCheck(&nz) != 0 {
		t.Fatal("binsecSNTRUPRecipCheck mismatch")
	}
	var st rqBaseState
	st.f[0] = 1
	st.g[0] = 3
	st.u[0] = 1
	st.r[0] = 1
	delta := int32(1)
	if got := binsecSNTRUPJumpDivStep(&st, &delta); got != delta {
		t.Fatalf("binsecSNTRUPJumpDivStep returned %d, want delta %d", got, delta)
	}
}
