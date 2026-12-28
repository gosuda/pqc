package xmss

import "testing"

func assertXMSSStepTreeCoord(t *testing.T, idx uint64, treeH int) {
	t.Helper()
	mask := (uint64(1) << uint(treeH)) - 1
	gotLeaf, gotNext, ok := xmssStepTreeCoordCore(idx, treeH)
	wantLeaf := uint32(idx & mask)
	wantNext := idx >> uint(treeH)
	if !ok || gotLeaf != wantLeaf || gotNext != wantNext {
		t.Fatalf("xmssStepTreeCoordCore(0x%x, %d) = (%d, 0x%x, %v), want (%d, 0x%x, true)",
			idx, treeH, gotLeaf, gotNext, ok, wantLeaf, wantNext)
	}
}

func TestXMSSStepTreeCoordCore(t *testing.T) {
	for _, badH := range []int{-1, 0, xmssMaxTreeH + 1} {
		if leaf, next, ok := xmssStepTreeCoordCore(42, badH); ok || leaf != 0 || next != 0 {
			t.Fatalf("xmssStepTreeCoordCore(42, %d) = (%d, %d, %v), want (0, 0, false)", badH, leaf, next, ok)
		}
	}

	indices := []uint64{0, 1, 31, 32, 37, 1023, 1024, (1 << 20) - 1, 1 << 20, 0x123456789ABCDEF0, ^uint64(0)}
	for _, treeH := range []int{1, 5, 10, 20} {
		for _, idx := range indices {
			assertXMSSStepTreeCoord(t, idx, treeH)
		}
	}
}
