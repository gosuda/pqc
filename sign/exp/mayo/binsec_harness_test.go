package mayo

import (
	"testing"

	"gosuda.org/pqc/internal/subtleext"
)

//go:noinline
func binsecMayoGF16Arith(aPtr, bPtr *byte) byte {
	return gf16Mul(gf16Inv(*aPtr), *bPtr)
}

//go:noinline
func binsecMayoMulAddGF16(dst, src *[16]byte, scalarPtr *byte) {
	mulAddGF16(dst[:], src[:], *scalarPtr)
}

//go:noinline
func binsecMayoPivotElimStep(aug *[20]byte, curRowPtr, needPtr *byte) uint8 {
	ls := linSys{m: 4, cols: 4, stride: 5, aug: aug[:]}
	var pivBuf [5]byte
	curRow := uint16(*curRowPtr)
	needMask := subtleext.SelectMaskU8(*needPtr)
	hasPivot := ls.findPivot(curRow, 0, needMask, pivBuf[:])
	hasPivotMask := subtleext.SelectMaskU8(hasPivot)
	ls.normalizePivot(0, pivBuf[:])
	ls.eliminate(curRow, 0, hasPivotMask, pivBuf[:])
	return hasPivot
}

func TestBinsecHarnessSymbolsReachable(t *testing.T) {
	a, b := byte(7), byte(7)
	if got := binsecMayoGF16Arith(&a, &b); got != 1 {
		t.Fatalf("binsecMayoGF16Arith(7, 7) = %d, want 1", got)
	}
	var dst, src [16]byte
	src[0] = 3
	scalar := byte(5)
	binsecMayoMulAddGF16(&dst, &src, &scalar)
	if dst[0] != gf16Mul(3, 5) {
		t.Fatalf("binsecMayoMulAddGF16 dst[0] = %d, want %d", dst[0], gf16Mul(3, 5))
	}
	var aug [20]byte
	aug[0], aug[4] = 3, 6
	aug[5], aug[9] = 3, 5
	curRow, need := byte(0), byte(1)
	if got := binsecMayoPivotElimStep(&aug, &curRow, &need); got != 1 {
		t.Fatalf("binsecMayoPivotElimStep = %d, want 1", got)
	}
	if aug[0] != 1 || aug[5] != 0 {
		t.Fatalf("binsecMayoPivotElimStep did not normalize/eliminate col 0: aug[0]=%d aug[5]=%d", aug[0], aug[5])
	}
}
