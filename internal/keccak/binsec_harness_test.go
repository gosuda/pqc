package keccak

import "testing"

//go:noinline
func binsecKeccakPermute1Round(a *[25]uint64) {
	permuteRoundPureGo(a, roundConstants[0])
}

func TestBinsecHarnessSymbolsReachable(t *testing.T) {
	var st [25]uint64
	binsecKeccakPermute1Round(&st)
	if st[0] != roundConstants[0] {
		t.Fatalf("binsecKeccakPermute1Round(zero)[0] = %#x, want %#x", st[0], roundConstants[0])
	}
}
