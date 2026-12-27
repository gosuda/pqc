package frodo

import (
	"testing"

	"gosuda.org/pqc/conservative/internal/subtleext"
)

//go:noinline
func binsecFrodoFOSelect(dst, a, b *[32]byte, okPtr *uint8) {
	*dst = *a
	subtleext.Copy32(*okPtr&1, dst, b)
}

func TestBinsecHarnessSymbolsReachable(t *testing.T) {
	var dst, a, b [32]byte
	var ok uint8
	binsecFrodoFOSelect(&dst, &a, &b, &ok)
}
