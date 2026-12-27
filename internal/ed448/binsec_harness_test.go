package ed448

import (
	"testing"

	"gosuda.org/pqc/internal/subtleext"
)

//go:noinline
func binsecEd448FeCMov(dst, src *fieldElem, condPtr *uint8) {
	feCMov(dst, src, *condPtr&1)
}

//go:noinline
func binsecEd448PointCMov(dst, src *projPoint, condPtr *uint8) {
	pointCMov(dst, src, *condPtr&1)
}

//go:noinline
func binsecEd448WindowLookup(out *projPoint, tbl *[16]projPoint, idxPtr *uint8) {
	nibble := *idxPtr & 0x0F
	pointIdentity(out)
	for j := uint8(1); j < 16; j++ {
		eq := subtleext.IsZeroU8(nibble ^ j)
		pointCMov(out, &tbl[j], eq)
	}
}

func TestBinsecHarnessSymbolsReachable(t *testing.T) {
	var a, b fieldElem
	var p, q projPoint
	var tbl [16]projPoint
	var cond uint8
	binsecEd448FeCMov(&a, &b, &cond)
	binsecEd448PointCMov(&p, &q, &cond)
	binsecEd448WindowLookup(&p, &tbl, &cond)
}
