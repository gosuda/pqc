package mceliece

import "testing"

//go:noinline
func binsecMcElieceBenesSwap(aPtr, bPtr *uint16, condPtr *uint8) {
	mcelieceBenesSwapPair(aPtr, bPtr, *condPtr&1)
}

//go:noinline
func binsecMcElieceBMStep(dPtr, bScalarPtr *uint16, lValPtr, stepPtr *uint32) uint16 {
	p12 := gfMul12(*dPtr, *bScalarPtr)
	p13 := gfMul13(*dPtr, *bScalarPtr)
	updM16, nextL, nextB := mcelieceBMUpdateStep(*dPtr, *bScalarPtr, *lValPtr, *stepPtr)
	*lValPtr = nextL
	*bScalarPtr = nextB
	return ((p12 ^ p13) & updM16) | (nextB & ^updM16)
}

//go:noinline
func binsecMcElieceCTBitOps(dst, src *[8]uint64, vPtr *uint64) uint64 {
	var tmp [8]uint64
	ctz := ctCTZ64(*vPtr)
	oneHot := ctOneHot64(ctz)
	mask := uint64(0) - (oneHot & 1)
	ctXorRowMasked(dst[:], src[:], tmp[:], mask)
	return oneHot ^ dst[0]
}

func TestBinsecHarnessSymbolsReachable(t *testing.T) {
	var a16, b16 uint16
	var cond uint8
	var lVal, step uint32
	var dst, src [8]uint64
	v := uint64(8)
	src[0] = 0x55AA
	binsecMcElieceBenesSwap(&a16, &b16, &cond)
	_ = binsecMcElieceBMStep(&a16, &b16, &lVal, &step)
	if got := binsecMcElieceCTBitOps(&dst, &src, &v); got != 8 {
		t.Fatalf("binsecMcElieceCTBitOps = %#x, want 0x8", got)
	}
}
