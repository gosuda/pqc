package mldsa

import (
	"testing"

	"gosuda.org/pqc/internal/kernels"
	"gosuda.org/pqc/internal/subtleext"
)

// Binsec/Rel ABIInternal verification targets for the ML-DSA constant-time signing
// rejection-check core (z-norm check, r0-norm check, and ct0/hint check, each with
// explicit DeclassifyBool rejection decision sites).

//go:noinline
func binsecSignZCheck(c, s1Hat, y *poly) bool {
	var cs1, z poly
	kernels.MLDSAPointwiseMontAccum((*[256]int32)(&cs1), (*[256]int32)(c), (*[256]int32)(s1Hat))
	polyReduce32(&cs1)
	kernels.MLDSAINTT((*[256]int32)(&cs1))
	for n := range 256 {
		z[n] = kernels.MLDSAReduce32(y[n] + cs1[n])
	}
	bad := polyCheckNormMask(&z, 131072-78)
	return subtleext.DeclassifyBool(bad != 0, "mldsa_reject_check")
}

//go:noinline
func binsecSignR0Check(c, s2Hat, w, rOut *poly) bool {
	var cs2, r0Poly poly
	kernels.MLDSAPointwiseMontAccum((*[256]int32)(&cs2), (*[256]int32)(c), (*[256]int32)(s2Hat))
	polyReduce32(&cs2)
	kernels.MLDSAINTT((*[256]int32)(&cs2))
	for n := range 256 {
		v := kernels.MLDSAReduce32(w[n] - cs2[n])
		rOut[n] = v
		_, r0Poly[n] = decomposeCoeff(kernels.MLDSAFreeze(v), 95232)
	}
	bad := polyCheckNormMask(&r0Poly, 95232-78)
	return subtleext.DeclassifyBool(bad != 0, "mldsa_reject_check")
}

//go:noinline
func binsecSignHintsCheck(c, t0Hat, rMinusCS2 *poly, hOut *[256]uint8) bool {
	var ct0, negCT0, wPrime poly
	kernels.MLDSAPointwiseMontAccum((*[256]int32)(&ct0), (*[256]int32)(c), (*[256]int32)(t0Hat))
	polyReduce32(&ct0)
	kernels.MLDSAINTT((*[256]int32)(&ct0))
	for n := range 256 {
		v := kernels.MLDSAReduce32(ct0[n])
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
	var c, s1, s2, t0, y, w, rOut poly
	var hOut [256]uint8
	_ = binsecSignZCheck(&c, &s1, &y)
	_ = binsecSignR0Check(&c, &s2, &w, &rOut)
	_ = binsecSignHintsCheck(&c, &t0, &rOut, &hOut)
}
