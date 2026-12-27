package x448

import "testing"

//go:noinline
func binsecX448CSwap(swapPtr *uint8, a, b *fieldElem) {
	feCSwap(*swapPtr&1, a, b)
}

//go:noinline
func binsecX448LadderStep(st *x448LadderState) {
	x448LadderStep(st)
}

func TestBinsecHarnessSymbolsReachable(t *testing.T) {
	var swap uint8
	var a, b fieldElem
	var st x448LadderState
	binsecX448CSwap(&swap, &a, &b)
	binsecX448LadderStep(&st)
}
