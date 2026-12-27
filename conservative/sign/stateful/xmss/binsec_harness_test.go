package xmss

import (
	"testing"

	"gosuda.org/pqc/conservative/internal/subtleext"
)

//go:noinline
func binsecWOTSChainMask(out, cur, next *[32]byte, activePtr *uint8) {
	*out = *cur
	subtleext.Copy32(*activePtr&1, out, next)
}

func TestBinsecHarnessSymbolsReachable(t *testing.T) {
	var out, cur, next [32]byte
	var active uint8
	binsecWOTSChainMask(&out, &cur, &next, &active)
}
