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

func TestBinsecSNTRUPHarnessAnchor(t *testing.T) {
	z := int32(0)
	nz := int32(5)
	if binsecSNTRUPRecipCheck(&z) != 1 || binsecSNTRUPRecipCheck(&nz) != 0 {
		t.Fatal("binsecSNTRUPRecipCheck mismatch")
	}
}
