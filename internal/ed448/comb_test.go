package ed448

import (
	"bytes"
	"encoding/binary"
	"math/bits"
	"math/rand/v2"
	"testing"

	"gosuda.org/pqc/internal/kernels"
)

var (
	testBasePointX = fieldElem{
		0x26a82bc70cc05e, 0x80e18b00938e26, 0xf72ab66511433b, 0xa3d3a46412ae1a,
		0x0f1767ea6de324, 0x36da9e14657047, 0xed221d15a622bf, 0x4f1970c66bed0d,
	}
	testBasePointY = fieldElem{
		0x08795bf230fa14, 0x132c4ed7c8ad98, 0x1ce67c39c4fdbd, 0x05a0c2d73ad3ff,
		0xa3984087789c1e, 0xc7624bea73736c, 0x248876203756c9, 0x693f46716eb6bc,
	}
)

func testPointBase(p *projPoint) {
	p.x = testBasePointX
	p.y = testBasePointY
	feOne(&p.z)
}

// testTwistPush maps an affine Edwards448 point (x, y) to the 4-isogenous twisted curve
// -X^2 + Y^2 = 1 - 39082*X^2*Y^2 via push(x, y) = (2xy/(y^2-x^2), (y^2+x^2)/(2-x^2-y^2)).
func testTwistPush(x, y *fieldElem) (tx, ty fieldElem) {
	var x2, y2, two, numX, denX, invDenX, numY, denY, invDenY fieldElem
	feSqr(&x2, x)
	feSqr(&y2, y)
	feOne(&two)
	feAdd(&two, &two, &two)

	feMul(&numX, x, y)
	feAdd(&numX, &numX, &numX)
	feSub(&denX, &y2, &x2)
	feInv(&invDenX, &denX)
	feMul(&tx, &numX, &invDenX)

	feAdd(&numY, &y2, &x2)
	feSub(&denY, &two, &numY)
	feInv(&invDenY, &denY)
	feMul(&ty, &numY, &invDenY)
	return tx, ty
}

func testProjToAffine(p *projPoint) (x, y fieldElem) {
	var zInv fieldElem
	feInv(&zInv, &p.z)
	feMul(&x, &p.x, &zInv)
	feMul(&y, &p.y, &zInv)
	return x, y
}

func verifyCombEntry(t *testing.T, v, idx int, teeth *[combW]projPoint) {
	t.Helper()
	const twoDPrimeNeg uint64 = 2 * 39082 // -2*d' = 78164
	pt := teeth[0]
	for bit := 1; bit < combW; bit++ {
		if (idx>>(bit-1))&1 == 1 {
			pointAdd(&pt, &pt, &teeth[bit])
		}
	}
	for range v * combE {
		pointDouble(&pt, &pt)
	}
	ax, ay := testProjToAffine(&pt)
	tx, ty := testTwistPush(&ax, &ay)

	var wantYPlusX, wantYMinusX, xy, d2tPos, wantD2T fieldElem
	feAdd(&wantYPlusX, &ty, &tx)
	feSub(&wantYMinusX, &ty, &tx)
	feMul(&xy, &tx, &ty)
	feMulSmall(&d2tPos, &xy, twoDPrimeNeg)
	feNeg(&wantD2T, &d2tPos)

	got := ed448CombTable[v*combTableSize+idx]
	if feEqual(&got.yPlusX, &wantYPlusX) != 1 ||
		feEqual(&got.yMinusX, &wantYMinusX) != 1 ||
		feEqual(&got.d2T, &wantD2T) != 1 {
		t.Fatalf("ed448CombTable[%d][%d] mismatch against direct Edwards448 doubling + push", v, idx)
	}
}

// TestCombTableMatchesDirectEdwardsDoubling verifies every single one of the 32
// precomputed ed448CombTable entries directly against repeated pointDouble and
// pointAdd on the Edwards448 basepoint G followed by push().
func TestCombTableMatchesDirectEdwardsDoubling(t *testing.T) {
	var teeth [combW]projPoint
	testPointBase(&teeth[0])
	for w := 1; w < combW; w++ {
		teeth[w] = teeth[w-1]
		for range combD {
			pointDouble(&teeth[w], &teeth[w])
		}
	}
	for v := range combV {
		for idx := range combTableSize {
			verifyCombEntry(t, v, idx, &teeth)
		}
	}
}

func testAddScalar(a, b *scalar) scalar {
	var out scalar
	var c uint64
	for i := range 7 {
		out[i], c = bits.Add64(a[i], b[i], c)
	}
	return out
}

func testSubScalar(a, b *scalar) scalar {
	var out scalar
	var borrow uint64
	for i := range 7 {
		out[i], borrow = bits.Sub64(a[i], b[i], borrow)
	}
	return out
}

func testScalarFromUint64(v uint64) scalar {
	return scalar{v}
}

// TestCombDifferentialEd448 cross-checks scalarBaseMultComb against variable-base
// pointScalarMult on edge scalars (0, 1, 2, 3, 4, L-1, L, L+1, 2L, 4L, 2^448-1)
// and 500 pseudorandom scalars.
func TestCombDifferentialEd448(t *testing.T) {
	var base projPoint
	testPointBase(&base)

	l := scalar(scalarOrderL)
	one := testScalarFromUint64(1)
	twoL := testAddScalar(&l, &l)
	fourL := testAddScalar(&twoL, &twoL)
	allFF := scalar{^uint64(0), ^uint64(0), ^uint64(0), ^uint64(0), ^uint64(0), ^uint64(0), ^uint64(0)}

	edges := []struct {
		name string
		s    scalar
	}{
		{"0", testScalarFromUint64(0)},
		{"1", one},
		{"2", testScalarFromUint64(2)},
		{"3", testScalarFromUint64(3)},
		{"4", testScalarFromUint64(4)},
		{"L-1", testSubScalar(&l, &one)},
		{"L", l},
		{"L+1", testAddScalar(&l, &one)},
		{"2L", twoL},
		{"4L", fourL},
		{"2^448-1", allFF},
	}

	for _, tc := range edges {
		var got, want projPoint
		var red scalar
		scReduce7(&red, &tc.s)
		scalarBaseMultComb(&got, &tc.s)
		pointScalarMult(&want, &base, &red)
		if !pointEqual(&got, &want) {
			t.Fatalf("edge scalar %s: comb != variable-base pointScalarMult", tc.name)
		}
	}

	rng := rand.New(rand.NewPCG(0x448ed448, 0xdeadbeef12345678))
	for i := range 500 {
		var k, red scalar
		for j := range 7 {
			k[j] = rng.Uint64()
		}
		scReduce7(&red, &k)
		var got, want projPoint
		scalarBaseMultComb(&got, &k)
		pointScalarMult(&want, &base, &red)
		if !pointEqual(&got, &want) {
			t.Fatalf("random scalar %d: comb != variable-base pointScalarMult", i)
		}
	}
}

// testX448LadderBasepoint computes X448(scalarBytes, 5) using the reference RFC 7748
// Montgomery ladder as an independent oracle for ScalarBaseMultX448.
func testX448LadderBasepoint(dst, scalarBytes *[56]byte) {
	var k [56]byte
	copy(k[:], scalarBytes[:])
	k[0] = kernels.X448ClampLow(k[0])
	k[55] = kernels.X448ClampHigh(k[55])

	var x1, x2, z2, x3, z3 fieldElem
	x1[0] = 5
	feOne(&x2)
	feZero(&z2)
	x3 = x1
	feOne(&z3)

	var swap uint8
	for bit := 447; bit >= 0; bit-- {
		kt := (k[bit/8] >> uint8(bit%8)) & 1
		swap ^= kt
		feCSwap(&x2, &x3, swap)
		feCSwap(&z2, &z3, swap)
		swap = kt

		var a, aa, b, bb, e, c, d, da, cb, sum, diff, a24e, t fieldElem
		feAdd(&a, &x2, &z2)
		feSqr(&aa, &a)
		feSub(&b, &x2, &z2)
		feSqr(&bb, &b)
		feSub(&e, &aa, &bb)
		feAdd(&c, &x3, &z3)
		feSub(&d, &x3, &z3)
		feMul(&da, &d, &a)
		feMul(&cb, &c, &b)
		feAdd(&sum, &da, &cb)
		feSqr(&x3, &sum)
		feSub(&diff, &da, &cb)
		feSqr(&diff, &diff)
		feMul(&z3, &x1, &diff)
		feMul(&x2, &aa, &bb)
		feMulSmall(&a24e, &e, ed448DNeg)
		feAdd(&t, &aa, &a24e)
		feMul(&z2, &e, &t)
	}
	feCSwap(&x2, &x3, swap)
	feCSwap(&z2, &z3, swap)

	var z2Inv, res fieldElem
	feInv(&z2Inv, &z2)
	feMul(&res, &x2, &z2Inv)
	feToBytes(dst, &res)
}

func verifyX448RFCVectors(t *testing.T) {
	t.Helper()
	rfcVectors := []struct {
		name string
		sk   string
		want string
	}{
		{
			name: "alice",
			sk:   "9a8f4925d1519f5775cf46b04b5800d4ee9ee8bae8bc5565d498c28dd9c9baf574a9419744897391006382a6f127ab1d9ac2d8c0a598726b",
			want: "9b08f7cc31b7e3e67d22d5aea121074a273bd2b83de09c63faa73d2c22c5d9bbc836647241d953d40c5b12da88120d53177f80e532c41fa0",
		},
		{
			name: "bob",
			sk:   "1c306a7ac2a0e2e0990b294470cba339e6453772b075811d8fad0d1d6927c120bb5ee8972b0d3e21374c9c921b09d1b0366f10b65173992d",
			want: "3eb7a829b0cd20f5bcfc0b599b6feccf6da4627107bdb0d4f345b43027d8b972fc3e34fb4232a13ca706dcb57aec3dae07bdc1c67bf33609",
		},
	}
	for _, tc := range rfcVectors {
		var sk, got, want [56]byte
		copy(sk[:], mustHex(t, tc.sk))
		copy(want[:], mustHex(t, tc.want))
		ScalarBaseMultX448(&got, &sk)
		if got != want {
			t.Fatalf("RFC 7748 %s mismatch:\ngot:  %x\nwant: %x", tc.name, got, want)
		}
	}
}

func verifyX448EdgeScalars(t *testing.T) {
	t.Helper()
	var zeroK, fourLK, allFFK [56]byte
	l := scalar(scalarOrderL)
	twoL := testAddScalar(&l, &l)
	fourL := testAddScalar(&twoL, &twoL)
	for i := range 7 {
		binary.LittleEndian.PutUint64(fourLK[i*8:(i+1)*8], fourL[i])
	}
	for i := range allFFK {
		allFFK[i] = 0xFF
	}
	for _, tc := range []struct {
		name string
		k    [56]byte
	}{
		{"zero", zeroK},
		{"4L", fourLK},
		{"all_ff", allFFK},
	} {
		var got, want [56]byte
		ScalarBaseMultX448(&got, &tc.k)
		testX448LadderBasepoint(&want, &tc.k)
		if !bytes.Equal(got[:], want[:]) {
			t.Fatalf("X448 edge %s mismatch:\ngot:  %x\nwant: %x", tc.name, got, want)
		}
	}
}

// TestCombDifferentialX448 cross-checks ScalarBaseMultX448 against the reference
// Montgomery ladder on RFC 7748 Alice/Bob vectors, edge scalars (0, 4*L, all-0xFF),
// and 500 pseudorandom scalars.
func TestCombDifferentialX448(t *testing.T) {
	verifyX448RFCVectors(t)
	verifyX448EdgeScalars(t)

	rng := rand.New(rand.NewPCG(0x77487748, 0x0123456789abcdef))
	for i := range 500 {
		var k, got, want [56]byte
		for j := range 7 {
			binary.LittleEndian.PutUint64(k[j*8:(j+1)*8], rng.Uint64())
		}
		ScalarBaseMultX448(&got, &k)
		testX448LadderBasepoint(&want, &k)
		if got != want {
			t.Fatalf("X448 random %d mismatch:\ngot:  %x\nwant: %x", i, got, want)
		}
	}

	var k, out [56]byte
	k[0] = 0x42
	if allocs := testing.AllocsPerRun(20, func() {
		ScalarBaseMultX448(&out, &k)
	}); allocs != 0 {
		t.Fatalf("ScalarBaseMultX448 allocs = %v, want 0", allocs)
	}
}

func BenchmarkScalarBaseMultVariableBase(b *testing.B) {
	var base, out projPoint
	testPointBase(&base)
	s := scalar{0x1122334455667788, 0x99aabbccddeeff00, 0x123456789abcdef0, 0x0fedcba987654321, 0xabcdef0123456789, 0x5555555555555555, 0x123456789abcdef}
	b.ReportAllocs()
	for b.Loop() {
		pointScalarMult(&out, &base, &s)
	}
}

func BenchmarkScalarBaseMultComb(b *testing.B) {
	var out projPoint
	s := scalar{0x1122334455667788, 0x99aabbccddeeff00, 0x123456789abcdef0, 0x0fedcba987654321, 0xabcdef0123456789, 0x5555555555555555, 0x123456789abcdef}
	b.ReportAllocs()
	for b.Loop() {
		scalarBaseMultComb(&out, &s)
	}
}

func BenchmarkScalarBaseMultX448(b *testing.B) {
	var k, out [56]byte
	k[0] = 0x9a
	k[55] = 0x6b
	b.ReportAllocs()
	for b.Loop() {
		ScalarBaseMultX448(&out, &k)
	}
}
