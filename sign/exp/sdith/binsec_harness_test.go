package sdith

import (
	"testing"

	"gosuda.org/pqc/sign/exp/internal/voleith"
)

//go:noinline
func binsecSDitHBarrettMod(x uint16) int {
	r1 := barrettModU16(x, 115)
	r3 := barrettModU16(x, 176)
	r5 := barrettModU16(x, 240)
	return r1 ^ r3 ^ r5
}

//go:noinline
func binsecSDitHCTSampleStep(perm, blk *[16]byte, jPtr, valPtr *byte) {
	ctSwapPerm(perm[:], 0, *jPtr)
	ctScatterByte(blk[:], perm[0], voleith.GF256Mul(*valPtr, perm[0]))
}

func TestBinsecHarnessSymbolsReachable(t *testing.T) {
	want := (235 % 115) ^ (235 % 176) ^ (235 % 240)
	if got := binsecSDitHBarrettMod(235); got != want {
		t.Fatalf("binsecSDitHBarrettMod(235) = %d, want %d", got, want)
	}
	var perm, blk [16]byte
	for i := range 16 {
		perm[i] = byte(i)
	}
	j, val := byte(3), byte(7)
	binsecSDitHCTSampleStep(&perm, &blk, &j, &val)
	if perm[0] != 3 || blk[3] != voleith.GF256Mul(7, 3) {
		t.Fatalf("binsecSDitHCTSampleStep mismatch: perm[0]=%d blk[3]=%d", perm[0], blk[3])
	}
}
