package mlkem

import (
	"testing"

	"gosuda.org/pqc/internal/subtleext"
)

// Binsec/Rel ABIInternal verification targets compiled directly into the standard
// `go test -c` test binary so Layer 3 analyzes real production Go ABIInternal code.

//go:noinline
func binsecEncodeMsg(dst *[32]byte, p *poly) {
	encodeMsg(dst, p)
}

//go:noinline
func binsecMLKEMDecryptCore(mOut *[32]byte, sHat, uHat *[maxK]poly, v *poly) {
	var w poly
	innerProdINTT(sHat, uHat, 2, &w)
	polySubFromInPlace(&w, v)
	encodeMsg(mOut, &w)
}

type binsecFOKeys struct {
	kBar    [SharedKeySize]byte
	kPrime  [SharedKeySize]byte
	ctPrime [MLKEM512CiphertextSize]byte
}

//go:noinline
func binsecMLKEMFOSelect(ssOut *[SharedKeySize]byte, sec *binsecFOKeys, ct *[MLKEM512CiphertextSize]byte) {
	eq := subtleext.IsZeroU8(ctDiffBytes(ct[:], sec.ctPrime[:]))
	*ssOut = sec.kBar
	subtleext.Copy32(eq, ssOut, &sec.kPrime)
}

//go:noinline
func binsecMLKEMCompressV4(dst *[128]byte, p *poly) {
	compressPolyV(dst[:], p, 4)
}

func TestBinsecHarnessSymbolsReachable(t *testing.T) {
	var dst [32]byte
	var p, v poly
	var sHat, uHat [maxK]poly
	var ss [SharedKeySize]byte
	var foSec binsecFOKeys
	var ct [MLKEM512CiphertextSize]byte
	var vOut [128]byte

	binsecEncodeMsg(&dst, &p)
	binsecMLKEMDecryptCore(&dst, &sHat, &uHat, &v)
	binsecMLKEMFOSelect(&ss, &foSec, &ct)
	binsecMLKEMCompressV4(&vOut, &p)
	if len(ss) != SharedKeySize {
		t.Fatal("unreachable")
	}
}
