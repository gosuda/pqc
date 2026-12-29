package ed448

import (
	"encoding/binary"
	"testing"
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
	ed448WindowLookup(out, tbl, *idxPtr&0x0F)
}

//go:noinline
func binsecEd448CombLookup(out *preTwistPointAffine, vPtr, idxPtr, negPtr *uint8) {
	ed448CombLookup(out, *vPtr&3, *idxPtr&7, *negPtr&1)
}

// binsecEd448RecodeMLSB exposes recodeMLSBComb to Binsec/Rel with layout P:64,S:56.
//
//go:noinline
func binsecEd448RecodeMLSB(out *[4][combV]uint32, scalarBytes *[56]byte) {
	var s scalar
	s[0] = binary.LittleEndian.Uint64(scalarBytes[0:8]) | 1
	s[1] = binary.LittleEndian.Uint64(scalarBytes[8:16])
	s[2] = binary.LittleEndian.Uint64(scalarBytes[16:24])
	s[3] = binary.LittleEndian.Uint64(scalarBytes[24:32])
	s[4] = binary.LittleEndian.Uint64(scalarBytes[32:40])
	s[5] = binary.LittleEndian.Uint64(scalarBytes[40:48])
	s[6] = binary.LittleEndian.Uint64(scalarBytes[48:56]) & ((1 << 62) - 1)
	out[0], out[1], out[2], out[3] = recodeMLSBComb(&s)
	clearScalar(&s)
}

// binsecEd448FeIsNegative exposes FeIsNegative to Binsec/Rel with layout P:1,S:64.
//
//go:noinline
func binsecEd448FeIsNegative(out *uint8, a *FieldElem) {
	*out = FeIsNegative(a)
}

// binsecEd448ScReduceWide exposes ScReduceWide112 to Binsec/Rel with layout P:56,S:112.
//
//go:noinline
func binsecEd448ScReduceWide(dst *Scalar, src *[112]byte) {
	ScReduceWide112(dst, src)
}

// binsecEd448FeInvSqrtSelect exposes FeInvSqrtSelect to Binsec/Rel with layout P:1,P:64,S:64,S:64,S:64.
//
//nolint:complexity // Binsec/Rel ABIInternal pointer harness layout requires 5 parameters
//go:noinline
func binsecEd448FeInvSqrtSelect(wasSqOut *uint8, out, r, check, u *FieldElem) {
	*wasSqOut = FeInvSqrtSelect(out, r, check, u)
}

func TestBinsecHarnessSymbolsReachable(t *testing.T) {
	var a, b fieldElem
	var p, q projPoint
	var tbl [16]projPoint
	var combPt preTwistPointAffine
	var recodeOut [4][combV]uint32
	var scalarBuf [56]byte
	var wideBuf [112]byte
	var scOut Scalar
	var v, idx, cond, negOut uint8
	binsecEd448FeCMov(&a, &b, &cond)
	binsecEd448PointCMov(&p, &q, &cond)
	binsecEd448WindowLookup(&p, &tbl, &cond)
	binsecEd448CombLookup(&combPt, &v, &idx, &cond)
	binsecEd448RecodeMLSB(&recodeOut, &scalarBuf)
	binsecEd448FeIsNegative(&negOut, &a)
	binsecEd448ScReduceWide(&scOut, &wideBuf)
	binsecEd448FeInvSqrtSelect(&negOut, &a, &b, &a, &b)
}
