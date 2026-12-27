package ed448

import "testing"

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
	ed448WindowLookup(out, tbl, *idxPtr&0x0F)
}

//go:noinline
func binsecEd448CombLookup(out *preTwistPointAffine, vPtr, idxPtr, negPtr *uint8) {
	ed448CombLookup(out, *vPtr&3, *idxPtr&7, *negPtr&1)
}

func TestBinsecHarnessSymbolsReachable(t *testing.T) {
	var a, b fieldElem
	var p, q projPoint
	var tbl [16]projPoint
	var combPt preTwistPointAffine
	var v, idx, cond uint8
	binsecEd448FeCMov(&a, &b, &cond)
	binsecEd448PointCMov(&p, &q, &cond)
	binsecEd448WindowLookup(&p, &tbl, &cond)
	binsecEd448CombLookup(&combPt, &v, &idx, &cond)
}
