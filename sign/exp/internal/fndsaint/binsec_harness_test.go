package fndsaint

import "testing"

//go:noinline
func binsecFNDSAIntNTTButterfly(uPtr, vPtr, twPtr *uint16) uint16 {
	u := *uPtr
	v := ModMul(*vPtr, *twPtr)
	lo := ModAdd(u, v)
	hi := ModSub(u, v)
	*uPtr = lo
	*vPtr = hi
	return lo ^ hi
}

//go:noinline
func binsecFNDSAIntVerifyNormStep(cPtr, prodPtr *uint16, s2Ptr *int16) uint64 {
	c := ModQ(int32(*cPtr))
	prod := ModQ(int32(*prodPtr))
	s1 := centeredDiffModQ(c, prod)
	v1 := int64(s1)
	v2 := int64(*s2Ptr)
	return uint64(v1*v1) + uint64(v2*v2)
}

//go:noinline
func binsecFNDSAIntModInvMask(a uint16) uint32 {
	inv, nz := ModInvMask(ReduceU16(a))
	return uint32(inv) | (uint32(nz) << 16)
}

func TestBinsecHarnessSymbolsReachable(t *testing.T) {
	u, v, tw := uint16(1234), uint16(5678), uint16(49)
	_ = binsecFNDSAIntNTTButterfly(&u, &v, &tw)
	c, prod := uint16(100), uint16(97)
	s2 := int16(-4)
	if got := binsecFNDSAIntVerifyNormStep(&c, &prod, &s2); got != 25 {
		t.Fatalf("binsecFNDSAIntVerifyNormStep = %d, want 25", got)
	}
	cHi, prodZero := uint16(Q-1), uint16(0)
	s2Zero := int16(0)
	if got := binsecFNDSAIntVerifyNormStep(&cHi, &prodZero, &s2Zero); got != 1 {
		t.Fatalf("binsecFNDSAIntVerifyNormStep(Q-1, 0, 0) = %d, want 1", got)
	}
	invRes := binsecFNDSAIntModInvMask(49)
	if invRes>>16 != 1 || ModMul(49, uint16(invRes&0xFFFF)) != 1 {
		t.Fatalf("binsecFNDSAIntModInvMask(49) = %#x, invalid inverse", invRes)
	}
}
