package lms

import "testing"

func assertLMSValidSigLayout(t *testing.T, p Parameters, dims lmsParamDims, leaves int) (int, int) {
	t.Helper()
	_, singlePK, singleSig, _, okS := lmsSizesCore(dims)
	if !okS {
		t.Fatal("lmsSizesCore returned !ok for valid parameter set")
	}
	cOff, otsOff, otsEnd, lmsTypeOff, authOff, authEnd, okValid := lmsSingleTreeSigLayoutCore(dims, lmsSigLayoutQuery{
		sigLen: int32(singleSig),
		pkLen:  int32(singlePK),
		q:      0,
		leaves: int32(leaves),
	})
	if !okValid {
		t.Fatal("lmsSingleTreeSigLayoutCore returned !ok for valid q=0")
	}
	if cOff != 8 || otsOff != 8+p.m || otsEnd != otsOff+p.p*p.m {
		t.Fatalf("unexpected OTS offsets: cOff=%d otsOff=%d otsEnd=%d", cOff, otsOff, otsEnd)
	}
	if lmsTypeOff != otsEnd || authOff != lmsTypeOff+4 || authEnd != singleSig {
		t.Fatalf("unexpected auth offsets: lmsTypeOff=%d authOff=%d authEnd=%d", lmsTypeOff, authOff, authEnd)
	}
	return singlePK, singleSig
}

func TestLMSCoreUnsigned32BitSafety(t *testing.T) {
	p := LMSSHA256M32H5W8()
	dims := p.dims()
	leaves, _, okL := lmsTreeBufferBytesCore(p.h, p.m)
	if !okL {
		t.Fatal("lmsTreeBufferBytesCore returned !ok for valid parameter set")
	}
	singlePK, singleSig := assertLMSValidSigLayout(t, p, dims, leaves)

	for _, q := range []uint32{uint32(leaves), 0x80000001, 0xFFFFFFFF} {
		if _, _, _, _, _, _, ok := lmsSingleTreeSigLayoutCore(dims, lmsSigLayoutQuery{
			sigLen: int32(singleSig),
			pkLen:  int32(singlePK),
			q:      q,
			leaves: int32(leaves),
		}); ok {
			t.Fatalf("lmsSingleTreeSigLayoutCore accepted out-of-range q=0x%08x (leaves=%d)", q, leaves)
		}
	}

	for _, nodeIdx := range []uint32{0, 1, uint32(2 * leaves), 0x80000001, 0xFFFFFFFF} {
		if _, _, _, ok := lmsAuthStepCore(nodeIdx, leaves); ok {
			t.Fatalf("lmsAuthStepCore accepted out-of-range nodeIdx=0x%08x (leaves=%d)", nodeIdx, leaves)
		}
	}
}

func TestLMSIndexSplitCore(t *testing.T) {
	for _, w := range []int{1, 2, 4, 8} {
		epb := 8 / w
		for idx := range 24 {
			byteIdx, lane, ok := lmsIndexSplitCore(idx, w)
			if !ok || byteIdx != idx/epb || lane != idx%epb {
				t.Fatalf("lmsIndexSplitCore(%d, %d) = (%d, %d, %v), want (%d, %d, true)", idx, w, byteIdx, lane, ok, idx/epb, idx%epb)
			}
		}
	}
	if _, _, ok := lmsIndexSplitCore(-1, 8); ok {
		t.Fatal("lmsIndexSplitCore accepted negative idx")
	}
	if _, _, ok := lmsIndexSplitCore(0, 3); ok {
		t.Fatal("lmsIndexSplitCore accepted invalid w=3")
	}
}

func TestLMSNodeSliceBoundsCore(t *testing.T) {
	for _, m := range []int{24, 32} {
		lo, hi, ok := lmsNodeSliceBoundsCore(4*m, 3, m)
		if !ok || lo != 3*m || hi != 4*m {
			t.Fatalf("lmsNodeSliceBoundsCore(4*%d, 3, %d) = (%d, %d, %v)", m, m, lo, hi, ok)
		}
		if _, _, okOOB := lmsNodeSliceBoundsCore(4*m, 4, m); okOOB {
			t.Fatalf("lmsNodeSliceBoundsCore accepted out-of-bounds idx=4 for m=%d", m)
		}
	}
	if _, _, ok := lmsNodeSliceBoundsCore(128, 0, 16); ok {
		t.Fatal("lmsNodeSliceBoundsCore accepted unsupported m=16")
	}
}

func TestLMSTreeBufferBytesCore(t *testing.T) {
	if leaves, total, ok := lmsTreeBufferBytesCore(25, 24); !ok || leaves != lmsMaxLeaves || total != 2*lmsMaxLeaves*24 {
		t.Fatalf("lmsTreeBufferBytesCore(25, 24) = (%d, %d, %v)", leaves, total, ok)
	}
	if _, _, ok := lmsTreeBufferBytesCore(25, 32); ok {
		t.Fatal("lmsTreeBufferBytesCore(25, 32) should reject overflow above lmsMaxTreeBytes")
	}
}
