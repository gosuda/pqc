package uov

import "testing"

//go:noinline
func binsecUOVGF16Arith(aPtr, bPtr *byte) byte {
	return gf16Mul(gf16Inv(*aPtr), *bPtr)
}

//go:noinline
func binsecUOVGF256Arith(aPtr, bPtr *byte) byte {
	return gf256Mul(gf256Inv(*aPtr), *bPtr)
}

//go:noinline
func binsecUOVPivotElimStep(aug16, aug256 *[20]byte) uint8 {
	p16 := Parameters{gf16: true}
	ok16 := pivotRow(p16, aug16[:], 4, 0)
	eliminateCol(p16, aug16[:], 4, 0)
	p256 := Parameters{gf16: false}
	ok256 := pivotRow(p256, aug256[:], 4, 0)
	eliminateCol(p256, aug256[:], 4, 0)
	return ok16 & ok256
}

func TestBinsecHarnessSymbolsReachable(t *testing.T) {
	a, b := byte(9), byte(9)
	if got := binsecUOVGF16Arith(&a, &b); got != 1 {
		t.Fatalf("binsecUOVGF16Arith(9, 9) = %d, want 1", got)
	}
	x, y := byte(0x53), byte(0x53)
	if got := binsecUOVGF256Arith(&x, &y); got != 1 {
		t.Fatalf("binsecUOVGF256Arith(0x53, 0x53) = %d, want 1", got)
	}
	var aug16, aug256 [20]byte
	aug16[0], aug16[5] = 5, 5
	aug256[0], aug256[5] = 0x53, 0x53
	if got := binsecUOVPivotElimStep(&aug16, &aug256); got != 1 {
		t.Fatalf("binsecUOVPivotElimStep = %d, want 1", got)
	}
	if aug16[0] != 1 || aug16[5] != 0 || aug256[0] != 1 || aug256[5] != 0 {
		t.Fatalf("binsecUOVPivotElimStep unexpected pivot/elim state")
	}
}
