package fndsaint_test

import (
	"math"
	"testing"

	"gosuda.org/pqc/sign/exp/internal/fndsaint"
)

func TestModReduceExactness(t *testing.T) {
	edgesU32 := []uint32{
		0, 1, fndsaint.Q - 1, fndsaint.Q, fndsaint.Q + 1,
		2*fndsaint.Q - 1, 2 * fndsaint.Q, 61444, 61445, 65535,
		(fndsaint.Q - 1) * (fndsaint.Q - 1),
		math.MaxInt32, math.MaxInt32 + 1, math.MaxUint32 - fndsaint.Q, math.MaxUint32,
	}
	for _, x := range edgesU32 {
		if got, want := fndsaint.ReduceU32(x), uint16(x%fndsaint.Q); got != want {
			t.Fatalf("ReduceU32(%d) = %d, want %d", x, got, want)
		}
	}
	for x := uint32(0); x <= 65535; x++ {
		if got, want := fndsaint.ReduceU16(uint16(x)), uint16(x%fndsaint.Q); got != want {
			t.Fatalf("ReduceU16(%d) = %d, want %d", x, got, want)
		}
	}
}

func TestModQAndInvExactness(t *testing.T) {
	edgesI32 := []int32{
		math.MinInt32, math.MinInt32 + 1, -100000, -fndsaint.Q - 1, -fndsaint.Q,
		-fndsaint.Q + 1, -1, 0, 1, fndsaint.Q - 1, fndsaint.Q, math.MaxInt32 - 1, math.MaxInt32,
	}
	for _, x := range edgesI32 {
		want := x % fndsaint.Q
		if want < 0 {
			want += fndsaint.Q
		}
		if got := fndsaint.ModQ(x); got != uint16(want) {
			t.Fatalf("ModQ(%d) = %d, want %d", x, got, want)
		}
	}
	if inv, nz := fndsaint.ModInvMask(0); inv != 0 || nz != 0 {
		t.Fatalf("ModInvMask(0) = (%d, %d), want (0, 0)", inv, nz)
	}
	for a := uint16(1); a < fndsaint.Q; a += 17 {
		inv, nz := fndsaint.ModInvMask(a)
		if nz != 1 || fndsaint.ModMul(a, inv) != 1 {
			t.Fatalf("ModInvMask(%d) = (%d, %d), prod = %d", a, inv, nz, fndsaint.ModMul(a, inv))
		}
	}
}

func makeTestPolys(n int) (a, b []uint16) {
	a = make([]uint16, n)
	b = make([]uint16, n)
	for i := range n {
		a[i] = fndsaint.ReduceU32(uint32(i*37 + 5))
		b[i] = fndsaint.ReduceU32(uint32(i*53 + 11))
	}
	return a, b
}

func schoolbookNegacyclicCoeff(a, b []uint16, k int) uint16 {
	n := len(a)
	var sum int64
	for i := range n {
		j := k - i
		sign := int64(1)
		if j < 0 {
			j += n
			sign = -1
		}
		sum += sign * int64(a[i]) * int64(b[j])
	}
	want := sum % fndsaint.Q
	if want < 0 {
		want += fndsaint.Q
	}
	return uint16(want)
}

func checkNTTForLogN(t *testing.T, logn uint8) {
	t.Helper()
	n, ok := fndsaint.DegreeForLogN(logn)
	if !ok {
		t.Fatalf("DegreeForLogN(%d) failed", logn)
	}
	a, b := makeTestPolys(n)
	cp := append([]uint16(nil), a...)
	fndsaint.NTTForward(cp, logn)
	fndsaint.NTTInverse(cp, logn)
	for i := range n {
		if cp[i] != a[i] {
			t.Fatalf("logn=%d NTT round-trip mismatch at %d: got %d, want %d", logn, i, cp[i], a[i])
		}
	}
	prod := fndsaint.PolyMulModQ(a, b, logn)
	if len(prod) != n {
		t.Fatalf("PolyMulModQ len = %d, want %d", len(prod), n)
	}
	for _, k := range []int{0, 1, n / 2, n - 1} {
		if want := schoolbookNegacyclicCoeff(a, b, k); prod[k] != want {
			t.Fatalf("logn=%d PolyMulModQ[%d] = %d, want %d", logn, k, prod[k], want)
		}
	}
}

func TestNTTRoundTripAndPolyMul(t *testing.T) {
	for _, logn := range []uint8{9, 10} {
		checkNTTForLogN(t, logn)
	}
}

func TestVerifyNormBoundAndCoreChecks(t *testing.T) {
	c := make([]uint16, 512)
	prod := make([]uint16, 512)
	s2 := make([]int16, 512)
	c[0] = 0
	prod[0] = 10 // diff = -10 mod Q -> sq = 100
	s2[0] = -20  // sq = 400
	if !fndsaint.VerifyNormBound(c, prod, s2, 500) {
		t.Fatal("VerifyNormBound rejected exact bound 500")
	}
	if fndsaint.VerifyNormBound(c, prod, s2, 499) {
		t.Fatal("VerifyNormBound accepted normSq 500 > 499")
	}
	if fndsaint.VerifyNormBound(c[:10], prod, s2, 500) {
		t.Fatal("VerifyNormBound accepted mismatched lengths")
	}
	if _, ok := fndsaint.NormTermBound(fndsaint.QHalf+1, 0); ok {
		t.Fatal("NormTermBound accepted out-of-range centered diff")
	}
	if _, ok := fndsaint.ComputePublicH(make([]int8, 512), make([]int8, 512), 9); ok {
		t.Fatal("ComputePublicH accepted zero f")
	}
}
