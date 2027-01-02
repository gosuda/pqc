package mldsa

import (
	"testing"

	"gosuda.org/pqc/internal/subtleext"
)

// Binsec/Rel ABIInternal verification targets for the ML-DSA constant-time signing
// rejection-check core (z-norm check across gamma1=131072 and gamma1=524288, r0-norm
// check, and ct0/hint check across gamma2=95232 (ML-DSA-44) and gamma2=261888
// (ML-DSA-65/87), each delegating directly to production row helpers with explicit
// DeclassifyBool rejection decision sites).

//go:noinline
func binsecSignZCheck(cs1, y *poly) bool {
	var z poly
	spec := paramSpec{gamma1: 131072, beta: 78}
	bad := spec.checkZRowNorm(y, cs1, &z)
	return subtleext.DeclassifyBool(bad != 0, "mldsa_reject_check")
}

//go:noinline
func binsecSignZCheck524288(cs1, y *poly) bool {
	var z poly
	spec := paramSpec{gamma1: 524288, beta: 196}
	bad := spec.checkZRowNorm(y, cs1, &z)
	return subtleext.DeclassifyBool(bad != 0, "mldsa_reject_check")
}

//go:noinline
func binsecSignR0Check(cs2, w, rOut *poly) bool {
	var r0Poly poly
	spec := paramSpec{gamma2: 95232, beta: 78}
	bad := spec.checkR0RowNorm(w, cs2, rOut, &r0Poly)
	return subtleext.DeclassifyBool(bad != 0, "mldsa_reject_check")
}

//go:noinline
func binsecSignR0Check261888(cs2, w, rOut *poly) bool {
	var r0Poly poly
	spec := paramSpec{gamma2: 261888, beta: 196}
	bad := spec.checkR0RowNorm(w, cs2, rOut, &r0Poly)
	return subtleext.DeclassifyBool(bad != 0, "mldsa_reject_check")
}

//go:noinline
func binsecSignHintsCheck(ct0In, rMinusCS2 *poly, hOut *[256]uint8) bool {
	var hs hintRowScratch
	spec := paramSpec{gamma2: 95232}
	bad, cnt := spec.checkHintsRowMask(ct0In, rMinusCS2, &hs, hOut)
	bad |= uint32((80 - int32(cnt)) >> 31)
	return subtleext.DeclassifyBool(bad != 0, "mldsa_reject_check")
}

//go:noinline
func binsecSignHintsCheck261888(ct0In, rMinusCS2 *poly, hOut *[256]uint8) bool {
	var hs hintRowScratch
	spec := paramSpec{gamma2: 261888}
	bad, cnt := spec.checkHintsRowMask(ct0In, rMinusCS2, &hs, hOut)
	bad |= uint32((55 - int32(cnt)) >> 31)
	return subtleext.DeclassifyBool(bad != 0, "mldsa_reject_check")
}

func TestBinsecHarnessSymbolsReachable(t *testing.T) {
	var cs1, cs2, ct0, y, w, rOut poly
	var hOut [256]uint8
	_ = binsecSignZCheck(&cs1, &y)
	_ = binsecSignZCheck524288(&cs1, &y)
	_ = binsecSignR0Check(&cs2, &w, &rOut)
	_ = binsecSignR0Check261888(&cs2, &w, &rOut)
	_ = binsecSignHintsCheck(&ct0, &rOut, &hOut)
	_ = binsecSignHintsCheck261888(&ct0, &rOut, &hOut)
}
