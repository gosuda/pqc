package lms

import "testing"

//go:noinline
func binsecLMSCoefW4(out *uint32, q *[lmsMaxM]byte) {
	hi, _ := lmsCoefCore(q[:], 0, 4)
	lo, _ := lmsCoefCore(q[:], 1, 4)
	*out = (hi << 4) | lo
}

//go:noinline
func binsecLMSChecksumW4(out *uint16, q *[lmsMaxM]byte) {
	csum, _ := lmsChecksumCore(q[:], lmsMaxM, 4, 4)
	*out = csum
}

//go:noinline
func binsecLMSPutReadU32Pair(buf *[8]byte, aPtr, bPtr *uint32) uint32 {
	_, _ = putU32Pair(buf[:], *aPtr, *bPtr)
	a, b, tail, _ := readU32Pair(buf[:])
	return a ^ b ^ uint32(len(tail))
}

//go:noinline
func binsecLMSReadU32BE(out *uint32, buf *[lmsMaxM]byte) {
	v, _ := lmsReadU32BECore(buf[:], 0)
	*out = v
}

func TestBinsecHarnessSymbolsReachable(t *testing.T) {
	var q [lmsMaxM]byte
	q[0] = 0x5A
	var coef uint32
	binsecLMSCoefW4(&coef, &q)
	if coef != 0x5A {
		t.Fatalf("binsecLMSCoefW4 = %#x, want 0x5a", coef)
	}
	var csum uint16
	binsecLMSChecksumW4(&csum, &q)
	if csum == 0 {
		t.Fatal("binsecLMSChecksumW4 = 0, want nonzero")
	}
	var pairBuf [8]byte
	a, b := uint32(0x11223344), uint32(0x55667788)
	if got := binsecLMSPutReadU32Pair(&pairBuf, &a, &b); got != (a ^ b) {
		t.Fatalf("binsecLMSPutReadU32Pair = %#x, want %#x", got, a^b)
	}
	var u uint32
	binsecLMSReadU32BE(&u, &q)
	if u != 0x5A000000 {
		t.Fatalf("binsecLMSReadU32BE = %#x, want 0x5a000000", u)
	}
}
