package mldsa

import (
	"testing"

	"gosuda.org/pqc/internal/subtleext"
)

// Binsec/Rel ABIInternal verification target for the ML-DSA-44 constant-time signing
// rejection-check core (computeZBadMask, computeR0BadMask, computeHintsBadMask, and
// all three DeclassifyBool rejection decision sites).

// binsecSignSec44 groups all secret ML-DSA-44 signing polynomials (5 * 4 * 1024 = 20480B)
// separately from public challenge polynomial c (1024B) and hintsOut (1024B).
type binsecSignSec44 struct {
	s1Hat [4]poly
	s2Hat [4]poly
	t0Hat [4]poly
	y     [4]poly
	w     [4]poly
}

//go:noinline
func binsecSignChecks44(sec *binsecSignSec44, c *poly, hintsOut *[4][256]uint8) bool {
	var sc signScratch
	sc.spec = paramTable[param44]
	sc.c = *c
	copy(sc.s1Hat[:4], sec.s1Hat[:])
	copy(sc.s2Hat[:4], sec.s2Hat[:])
	copy(sc.t0Hat[:4], sec.t0Hat[:])
	copy(sc.w[:4], sec.w[:])
	var yFull [maxL]poly
	copy(yFull[:4], sec.y[:])
	zBad := sc.computeZBadMask(&yFull)
	if subtleext.DeclassifyBool(zBad != 0, "mldsa_reject_check") {
		return false
	}
	var rMinusCS2 [maxK]poly
	if subtleext.DeclassifyBool(sc.computeR0BadMask(&rMinusCS2) != 0, "mldsa_reject_check") {
		return false
	}
	var hints [maxK][256]uint8
	if subtleext.DeclassifyBool(sc.computeHintsBadMask(&rMinusCS2, &hints) != 0, "mldsa_reject_check") {
		return false
	}
	copy(hintsOut[:], hints[:4])
	return true
}

func TestBinsecHarnessSymbolsReachable(t *testing.T) {
	var sec binsecSignSec44
	var c poly
	var hints [4][256]uint8
	_ = binsecSignChecks44(&sec, &c, &hints)
}
