package frodo

import "testing"

//go:noinline
func binsecFrodoFOSelect(dst, a, b *[32]byte, okPtr *uint8) {
	frodoFOSelect(dst[:], a[:], b[:], *okPtr&1)
}

func TestBinsecHarnessSymbolsReachable(t *testing.T) {
	var dst, a, b [32]byte
	var ok uint8
	binsecFrodoFOSelect(&dst, &a, &b, &ok)
}
