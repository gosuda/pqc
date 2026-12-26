package kernels

import "testing"

func TestX448CarryStepKernel(t *testing.T) {
	lo := uint64(0x7fffffffffffffff)
	hi := uint64(0x123456)
	cin := uint64(0x3fffffffffffffff)
	gotC := X448CarryStep(lo, hi, cin)
	sumLo := lo + cin
	var c64 uint64
	if sumLo < lo {
		c64 = 1
	}
	wantC := (sumLo >> 56) | ((hi + c64) << 8)
	if gotC != wantC {
		t.Fatalf("X448CarryStep = %x, want %x", gotC, wantC)
	}
}

func checkX448RoundParity(t *testing.T, round int, a, b *[8]uint64) {
	t.Helper()
	var mAsm, mGo, sAsm, sGo, mSelf [8]uint64
	X448FeMul(&mAsm, a, b)
	X448FeMulPureGo(&mGo, a, b)
	if mAsm != mGo {
		t.Fatalf("round %d X448FeMul mismatch:\nasm: %x\ngo:  %x", round, mAsm, mGo)
	}
	X448FeSqr(&sAsm, a)
	X448FeSqrPureGo(&sGo, a)
	if sAsm != sGo {
		t.Fatalf("round %d X448FeSqr mismatch:\nasm: %x\ngo:  %x", round, sAsm, sGo)
	}
	X448FeMul(&mSelf, a, a)
	if sAsm != mSelf {
		t.Fatalf("round %d X448FeSqr != X448FeMul(a,a)", round)
	}
	mAlias := *a
	X448FeMul(&mAlias, &mAlias, b)
	if mAlias != mGo {
		t.Fatalf("round %d X448FeMul aliasing dst==a mismatch", round)
	}
	sAlias := *a
	X448FeSqr(&sAlias, &sAlias)
	if sAlias != sGo {
		t.Fatalf("round %d X448FeSqr aliasing dst==a mismatch", round)
	}
}

func TestX448AsmParity(t *testing.T) {
	var a, b [8]uint64
	for round := range 64 {
		for i := range 8 {
			a[i] = (uint64(round*131+i*17+1) * 0x9e3779b97f4a7c15) & x448Mask56
			b[i] = (uint64(round*257+i*31+3) * 0xbf58476d1ce4e5b9) & x448Mask56
		}
		if round == 0 {
			for i := range 8 {
				a[i] = x448Mask56
				b[i] = x448Mask56
			}
		}
		checkX448RoundParity(t, round, &a, &b)
	}
}
