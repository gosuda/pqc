package kernels

import "testing"

func TestPhase2ScalarKernels(t *testing.T) {
	checkSNTRUPScalarKernels(t)
	checkHQCScalarKernels(t)
	checkFrodoAndX448ScalarKernels(t)
}

func checkSNTRUPScalarKernels(t *testing.T) {
	t.Helper()
	for x := -32768; x <= 32767; x++ {
		got := F3Freeze(int16(x))
		if got < -1 || got > 1 || (x-int(got))%3 != 0 {
			t.Fatalf("F3Freeze(%d) = %d", x, got)
		}
	}
	checkFq := func(name string, fn func(int32) int16, q int32) {
		half := (q - 1) / 2
		for _, a := range []int32{-33554432, -q*q - 5, -q, -half - 1, -half, -1, 0, 1, half, half + 1, q, q*q + 5, 33554432} {
			r := fn(a)
			if int32(r) < -half || int32(r) > half || (a-int32(r))%q != 0 {
				t.Fatalf("%s(%d) = %d", name, a, r)
			}
		}
	}
	checkFq("FqFreeze4591", FqFreeze4591, 4591)
	checkFq("FqFreeze7177", FqFreeze7177, 7177)
	checkFq("FqFreeze7879", FqFreeze7879, 7879)
	checkDivStepInnerKernel(t)
}

func checkDivStepInnerKernel(t *testing.T) {
	t.Helper()
	for _, delta := range []int32{-4096, -1, 0, 1, 2, 4096} {
		for _, g0 := range []int16{-2295, -1, 0, 1, 2295} {
			packed := DivStepInner(delta, g0)
			swap := packed >> 31
			dNew := int32(int16(packed & 0xFFFF))
			wantSwap := uint32(0)
			wantD := delta + 1
			if delta > 0 && g0 != 0 {
				wantSwap = 1
				wantD = 1 - delta
			}
			if swap != wantSwap || dNew != wantD {
				t.Fatalf("DivStepInner(%d,%d) = (%d,%d), want (%d,%d)", delta, g0, swap, dNew, wantSwap, wantD)
			}
		}
	}
}

func gf256MulRefTest(a, b int) uint8 {
	var want uint16
	for i := range 8 {
		if (b>>i)&1 != 0 {
			want ^= uint16(a&0xFF) << i
		}
	}
	for bit := 14; bit >= 8; bit-- {
		if (want>>bit)&1 != 0 {
			want ^= uint16(0x11d) << (bit - 8)
		}
	}
	return uint8(want & 0xFF)
}

func checkHQCScalarKernels(t *testing.T) {
	t.Helper()
	for a := range 256 {
		for b := range 256 {
			got := HQCGFMul(uint8(a&0xFF), uint8(b&0xFF))
			if want := gf256MulRefTest(a, b); got != want {
				t.Fatalf("HQCGFMul(%d,%d) = %d, want %d", a, b, got, want)
			}
		}
	}
	checkBarrett := func(name string, fn func(uint32) uint16, n uint32) {
		for _, x := range []uint32{0, 1, n - 1, n, n + 1, 2*n - 1, 2 * n, 1000000, 16777214, 16777215} {
			if got := fn(x); uint32(got) != x%n {
				t.Fatalf("%s(%d) = %d, want %d", name, x, got, x%n)
			}
		}
	}
	checkBarrett("HQCBarrettReduce17669", HQCBarrettReduce17669, 17669)
	checkBarrett("HQCBarrettReduce35851", HQCBarrettReduce35851, 35851)
	checkBarrett("HQCBarrettReduce57637", HQCBarrettReduce57637, 57637)
}

func checkFrodoAndX448ScalarKernels(t *testing.T) {
	t.Helper()
	h := HQCRMHadamardStep(1234, -567)
	if int16(h>>16) != 1234-567 || int16(h&0xFFFF) != 1234+567 {
		t.Fatalf("HQCRMHadamardStep mismatch: %x", h)
	}
	if HQCCTDupCheckStep(42, 42, 0) != 1 || HQCCTDupCheckStep(42, 43, 0) != 0 || HQCCTDupCheckStep(42, 43, 1) != 1 {
		t.Fatal("HQCCTDupCheckStep mismatch")
	}
	if FrodoMAC4x8Lane(10, 2, 3, 4, 5, 6, 7, 8, 9) != 10+6+20+42+72 {
		t.Fatal("FrodoMAC4x8Lane mismatch")
	}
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

func TestPhase2AsmParity(t *testing.T) {
	var dstA, dstB [16]int32
	var poly [16]int16
	for i := range 16 {
		dstA[i] = int32(i*1000 - 7000)
		dstB[i] = dstA[i]
		poly[i] = int16(i*301 - 2200)
	}
	SNTRUPPolyMulAcc16(&dstA, &poly, -1937)
	SNTRUPPolyMulAcc16PureGo(&dstB, &poly, -1937)
	if dstA != dstB {
		t.Fatalf("SNTRUPPolyMulAcc16 asm/purego mismatch:\ngot:  %v\nwant: %v", dstA, dstB)
	}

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

func TestGF2XorBlock8(t *testing.T) {
	var dstA, dstB, src [8]uint64
	for i := range 8 {
		dstA[i] = uint64(i)*0x1111111111111111 + 3
		dstB[i] = dstA[i]
		src[i] = uint64(i)*0x2222222222222222 + 7
	}
	GF2XorBlock8(&dstA, &src)
	GF2XorBlock8PureGo(&dstB, &src)
	if dstA != dstB {
		t.Fatalf("GF2XorBlock8 mismatch:\ngot:  %x\nwant: %x", dstA, dstB)
	}
	for i := range 8 {
		want := (uint64(i)*0x1111111111111111 + 3) ^ (uint64(i)*0x2222222222222222 + 7)
		if dstA[i] != want {
			t.Fatalf("GF2XorBlock8 word %d = %x, want %x", i, dstA[i], want)
		}
	}
}
