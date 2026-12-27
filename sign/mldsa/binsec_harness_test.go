package mldsa

import (
	"testing"

	"gosuda.org/pqc/internal/kernels"
	"gosuda.org/pqc/internal/subtleext"
)

// Binsec/Rel ABIInternal verification targets for the ML-DSA constant-time signing
// rejection-check core (z-norm check, r0-norm check, and ct0/hint check, each with
// explicit DeclassifyBool rejection decision sites). The NTT/INTT and pointwise
// polynomial layers are verified separately at machine-code level by CryptoLine and
// ctaudit objdump, keeping symbolic exploration bounded without VM OOM.

//go:noinline
func binsecSignZCheck(cs1, y *poly) bool {
	var z poly
	for n := range 256 {
		z[n] = kernels.MLDSAReduce32(y[n] + cs1[n])
	}
	bad := polyCheckNormMask(&z, 131072-78)
	return subtleext.DeclassifyBool(bad != 0, "mldsa_reject_check")
}

//go:noinline
func binsecSignR0Check(cs2, w, rOut *poly) bool {
	var r0Poly poly
	for n := range 256 {
		v := kernels.MLDSAReduce32(w[n] - cs2[n])
		rOut[n] = v
		_, r0Poly[n] = decomposeCoeff(kernels.MLDSAFreeze(v), 95232)
	}
	bad := polyCheckNormMask(&r0Poly, 95232-78)
	return subtleext.DeclassifyBool(bad != 0, "mldsa_reject_check")
}

//go:noinline
func binsecSignHintsCheck(ct0In, rMinusCS2 *poly, hOut *[256]uint8) bool {
	var ct0, negCT0, wPrime poly
	for n := range 256 {
		v := kernels.MLDSAReduce32(ct0In[n])
		ct0[n] = v
		negCT0[n] = -v
		wPrime[n] = rMinusCS2[n] + v
	}
	bad := polyCheckNormMask(&ct0, 95232)
	cnt := makePolyHints(hOut, &negCT0, &wPrime, 95232)
	bad |= uint32((80 - int32(cnt)) >> 31)
	return subtleext.DeclassifyBool(bad != 0, "mldsa_reject_check")
}

func TestBinsecHarnessSymbolsReachable(t *testing.T) {
	var cs1, cs2, ct0, y, w, rOut poly
	var hOut [256]uint8
	_ = binsecSignZCheck(&cs1, &y)
	_ = binsecSignR0Check(&cs2, &w, &rOut)
	_ = binsecSignHintsCheck(&ct0, &rOut, &hOut)
}
