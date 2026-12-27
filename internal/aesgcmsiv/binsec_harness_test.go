package aesgcmsiv

import "testing"

//go:noinline
func binsecPolyvalMulHalf(dst, z, a *u128, limbPtr *uint64) {
	*dst = polyvalMulHalf(*z, *a, *limbPtr)
}

func TestBinsecHarnessSymbolsReachable(t *testing.T) {
	var dst, z, a u128
	var limb uint64
	binsecPolyvalMulHalf(&dst, &z, &a, &limb)
}
