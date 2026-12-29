package hqc

import "testing"

//go:noinline
func binsecHQCRMDecodeStep(w *[128]int16) uint8 {
	var transformed [128]int16
	rmHadamardTransform(&transformed, w)
	return rmFindPeakByte(&transformed)
}

//go:noinline
func binsecHQCFOSelect(dst, a, b *[SharedKeySize]byte, okPtr *uint8) {
	hqcFOSelect(dst, a, b, *okPtr&1)
}

//go:noinline
func binsecHQCCLMul64(a, b uint64) uint64 {
	hi, lo := clmul64(a, b)
	return hi ^ lo
}

func TestBinsecHarnessSymbolsReachable(t *testing.T) {
	var w [128]int16
	var dst, a, b [SharedKeySize]byte
	var ok uint8
	_ = binsecHQCRMDecodeStep(&w)
	binsecHQCFOSelect(&dst, &a, &b, &ok)
	if got := binsecHQCCLMul64(3, 5); got != 15 {
		t.Fatalf("binsecHQCCLMul64(3, 5) = %d, want 15", got)
	}
}
