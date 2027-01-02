package mlkem

import "testing"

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

//go:noinline
func binsecMLKEMDecryptCore768(mOut *[32]byte, sHat, uHat *[maxK]poly, v *poly) {
	var w poly
	innerProdINTT(sHat, uHat, 3, &w)
	polySubFromInPlace(&w, v)
	encodeMsg(mOut, &w)
}

//go:noinline
func binsecMLKEMDecryptCore1024(mOut *[32]byte, sHat, uHat *[maxK]poly, v *poly) {
	var w poly
	innerProdINTT(sHat, uHat, 4, &w)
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
	foSelectKey32(ssOut, &sec.kBar, &sec.kPrime, ctDiffBytes(ct[:], sec.ctPrime[:]))
}

type binsecFOKeys768 struct {
	kBar    [SharedKeySize]byte
	kPrime  [SharedKeySize]byte
	ctPrime [MLKEM768CiphertextSize]byte
}

//go:noinline
func binsecMLKEMFOSelect768(ssOut *[SharedKeySize]byte, sec *binsecFOKeys768, ct *[MLKEM768CiphertextSize]byte) {
	foSelectKey32(ssOut, &sec.kBar, &sec.kPrime, ctDiffBytes(ct[:], sec.ctPrime[:]))
}

type binsecFOKeys1024 struct {
	kBar    [SharedKeySize]byte
	kPrime  [SharedKeySize]byte
	ctPrime [MLKEM1024CiphertextSize]byte
}

//go:noinline
func binsecMLKEMFOSelect1024(ssOut *[SharedKeySize]byte, sec *binsecFOKeys1024, ct *[MLKEM1024CiphertextSize]byte) {
	foSelectKey32(ssOut, &sec.kBar, &sec.kPrime, ctDiffBytes(ct[:], sec.ctPrime[:]))
}

//go:noinline
func binsecMLKEMCompressV4(dst *[128]byte, p *poly) {
	compressPolyV(dst[:], p, 4)
}

//go:noinline
func binsecMLKEMCompressV5(dst *[160]byte, p *poly) {
	compressPolyV(dst[:], p, 5)
}

func TestBinsecHarnessSymbolsReachable(t *testing.T) {
	var dst [32]byte
	var p, v poly
	var sHat, uHat [maxK]poly
	var ss [SharedKeySize]byte
	var foSec binsecFOKeys
	var foSec768 binsecFOKeys768
	var foSec1024 binsecFOKeys1024
	var ct [MLKEM512CiphertextSize]byte
	var ct768 [MLKEM768CiphertextSize]byte
	var ct1024 [MLKEM1024CiphertextSize]byte
	var vOut [128]byte
	var vOut5 [160]byte

	binsecEncodeMsg(&dst, &p)
	binsecMLKEMDecryptCore(&dst, &sHat, &uHat, &v)
	binsecMLKEMDecryptCore768(&dst, &sHat, &uHat, &v)
	binsecMLKEMDecryptCore1024(&dst, &sHat, &uHat, &v)
	binsecMLKEMFOSelect(&ss, &foSec, &ct)
	binsecMLKEMFOSelect768(&ss, &foSec768, &ct768)
	binsecMLKEMFOSelect1024(&ss, &foSec1024, &ct1024)
	binsecMLKEMCompressV4(&vOut, &p)
	binsecMLKEMCompressV5(&vOut5, &p)
	if len(ss) != SharedKeySize {
		t.Fatal("unreachable")
	}
}
