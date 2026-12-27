package mceliece

import (
	"testing"

	"gosuda.org/pqc/conservative/internal/subtleext"
)

//go:noinline
func binsecMcElieceBenesSwap(aPtr, bPtr, condPtr *uint64) {
	mask := uint64(0) - (*condPtr & 1)
	diff := (*aPtr ^ *bPtr) & mask
	*aPtr ^= diff
	*bPtr ^= diff
}

//go:noinline
func binsecMcElieceBMStep(aPtr, bPtr *uint16) uint16 {
	p12 := gfMul12(*aPtr, *bPtr)
	p13 := gfMul13(*aPtr, *bPtr)
	nz := subtleext.IsNonZeroU32(uint32(p12))
	mask := uint16(0) - uint16(nz)
	return (p12 & mask) | (p13 & ^mask)
}

func TestBinsecHarnessSymbolsReachable(t *testing.T) {
	var a64, b64, cond uint64
	var a16, b16 uint16
	binsecMcElieceBenesSwap(&a64, &b64, &cond)
	_ = binsecMcElieceBMStep(&a16, &b16)
}
