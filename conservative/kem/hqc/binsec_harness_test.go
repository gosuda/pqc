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

func TestBinsecHarnessSymbolsReachable(t *testing.T) {
	var w [128]int16
	var dst, a, b [SharedKeySize]byte
	var ok uint8
	_ = binsecHQCRMDecodeStep(&w)
	binsecHQCFOSelect(&dst, &a, &b, &ok)
}
