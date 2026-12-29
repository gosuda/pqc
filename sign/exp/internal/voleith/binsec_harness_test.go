package voleith

import "testing"

//go:noinline
func binsecVoleithGF256Arith(aPtr, bPtr *byte) byte {
	return GF256Mul(GF256Inv(*aPtr), *bPtr)
}

//go:noinline
func binsecVoleithTransposeCol(out *[8]Elem, col *[1]byte) {
	transposeVoleColBits(out[:], col[:], 0, 3)
}

func TestBinsecHarnessSymbolsReachable(t *testing.T) {
	a, b := byte(0x53), byte(0x53)
	if got := binsecVoleithGF256Arith(&a, &b); got != 1 {
		t.Fatalf("binsecVoleithGF256Arith(0x53, 0x53) = %d, want 1", got)
	}
	var out [8]Elem
	col := [1]byte{0x05}
	binsecVoleithTransposeCol(&out, &col)
	if out[0][0] != (uint64(1)<<3) || out[1][0] != 0 || out[2][0] != (uint64(1)<<3) {
		t.Fatalf("binsecVoleithTransposeCol unexpected output: %x", out)
	}
}
