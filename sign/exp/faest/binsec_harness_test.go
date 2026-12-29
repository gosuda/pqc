package faest

import (
	"testing"

	"gosuda.org/pqc/sign/exp/internal/voleith"
)

//go:noinline
func binsecFAESTSBoxByte(bPtr *byte) byte {
	return aesAffineByte(voleith.GF256Inv(*bPtr))
}

//go:noinline
func binsecFAESTMixColumns(st *[16]byte) {
	shiftRowsPlain(st)
	mixColumnsPlain(st)
}

func TestBinsecHarnessSymbolsReachable(t *testing.T) {
	in := byte(0x00)
	if got := binsecFAESTSBoxByte(&in); got != 0x63 {
		t.Fatalf("binsecFAESTSBoxByte(0x00) = %#x, want 0x63", got)
	}
	var st [16]byte
	st[0] = 0x01
	binsecFAESTMixColumns(&st)
	if st[0] != 0x02 || st[1] != 0x01 || st[2] != 0x01 || st[3] != 0x03 {
		t.Fatalf("binsecFAESTMixColumns unexpected first column: %x", st[:4])
	}
}
