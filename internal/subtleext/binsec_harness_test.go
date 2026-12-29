package subtleext

import "testing"

//go:noinline
func binsecSubtleEqual32(a, b *[32]byte) uint8 {
	return Equal32(a, b)
}

//go:noinline
func binsecSubtleSelectMaskU32(cond uint32) uint32 {
	return SelectMaskU32(cond)
}

func TestBinsecHarnessSymbolsReachable(t *testing.T) {
	var a, b [32]byte
	if got := binsecSubtleEqual32(&a, &b); got != 1 {
		t.Fatalf("binsecSubtleEqual32(equal) = %d, want 1", got)
	}
	b[31] = 1
	if got := binsecSubtleEqual32(&a, &b); got != 0 {
		t.Fatalf("binsecSubtleEqual32(diff) = %d, want 0", got)
	}
	if got := binsecSubtleSelectMaskU32(0); got != 0 {
		t.Fatalf("binsecSubtleSelectMaskU32(0) = %#x, want 0", got)
	}
	if got := binsecSubtleSelectMaskU32(1); got != 0xFFFFFFFF {
		t.Fatalf("binsecSubtleSelectMaskU32(1) = %#x, want 0xFFFFFFFF", got)
	}
}
