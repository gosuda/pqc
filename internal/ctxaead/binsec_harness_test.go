package ctxaead

import "testing"

//go:noinline
func binsecCTXTagEqual(got, want *[CTXTagSize]byte) uint8 {
	return equalCTXTag(got, want)
}

func TestBinsecHarnessSymbolsReachable(t *testing.T) {
	var a, b [CTXTagSize]byte
	if got := binsecCTXTagEqual(&a, &b); got != 1 {
		t.Fatalf("binsecCTXTagEqual(equal) = %d, want 1", got)
	}
	b[CTXTagSize-1] = 1
	if got := binsecCTXTagEqual(&a, &b); got != 0 {
		t.Fatalf("binsecCTXTagEqual(diff) = %d, want 0", got)
	}
}
