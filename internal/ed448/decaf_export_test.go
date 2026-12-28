package ed448

import (
	"encoding/binary"
	"math/big"
	"math/rand/v2"
	"testing"
)

func goldilocksPrimeBig() *big.Int {
	p := new(big.Int).Lsh(big.NewInt(1), 448)
	p.Sub(p, new(big.Int).Lsh(big.NewInt(1), 224))
	p.Sub(p, big.NewInt(1))
	return p
}

func ed448OrderLBig() *big.Int {
	var buf [56]byte
	for i := range 7 {
		binary.LittleEndian.PutUint64(buf[i*8:(i+1)*8], scalarOrderL[i])
	}
	return leBytesToBig(buf[:])
}

func leBytesToBig(b []byte) *big.Int {
	rev := make([]byte, len(b))
	for i := range b {
		rev[len(b)-1-i] = b[i]
	}
	return new(big.Int).SetBytes(rev)
}

func bigToFieldElem(x *big.Int) FieldElem {
	p := goldilocksPrimeBig()
	v := new(big.Int).Mod(x, p)
	var b [56]byte
	be := v.Bytes()
	for i := range be {
		b[len(be)-1-i] = be[i]
	}
	var out FieldElem
	FeFromBytesStrict(&out, &b)
	return out
}

func fieldElemToBig(a *FieldElem) *big.Int {
	var b [56]byte
	FeToBytes(&b, a)
	return leBytesToBig(b[:])
}

func scalarToBig(s *Scalar) *big.Int {
	var b [56]byte
	for i := range 7 {
		binary.LittleEndian.PutUint64(b[i*8:(i+1)*8], s[i])
	}
	return leBytesToBig(b[:])
}

func randFieldElem(rng *rand.Rand) FieldElem {
	var fe FieldElem
	for j := range 8 {
		fe[j] = rng.Uint64() & mask56
	}
	return fe
}

func checkFeIsNegativeEdges(t *testing.T) {
	t.Helper()
	p := goldilocksPrimeBig()
	edges := []struct {
		name string
		fe   FieldElem
		want uint8
	}{
		{"zero", FieldElem{}, 0},
		{"one", FieldElem{1}, 1},
		{"two", FieldElem{2}, 0},
		{"p_minus_1", bigToFieldElem(new(big.Int).Sub(p, big.NewInt(1))), 0},
		{"p_minus_2", bigToFieldElem(new(big.Int).Sub(p, big.NewInt(2))), 1},
		{"unreduced_p", FieldElem{mask56, mask56, mask56, mask56, mask56 - 1, mask56, mask56, mask56}, 0},
		{"unreduced_p_plus_1", FieldElem{0, 0, 0, 0, mask56, mask56, mask56, mask56}, 1},
		{"unreduced_all_ff", FieldElem{mask56, mask56, mask56, mask56, mask56, mask56, mask56, mask56}, 0},
	}
	for _, tc := range edges {
		orig := tc.fe
		got := FeIsNegative(&tc.fe)
		if got != tc.want {
			t.Fatalf("%s: FeIsNegative = %d, want %d", tc.name, got, tc.want)
		}
		if tc.fe != orig {
			t.Fatalf("%s: FeIsNegative mutated caller input", tc.name)
		}
	}
}

func TestFeIsNegative(t *testing.T) {
	checkFeIsNegativeEdges(t)
	rng := rand.New(rand.NewPCG(0xdecaf001, 0x44800001))
	for i := range 200 {
		fe := randFieldElem(rng)
		got := FeIsNegative(&fe)
		want := uint8(fieldElemToBig(&fe).Bit(0))
		if got != want {
			t.Fatalf("random %d: FeIsNegative = %d, want %d", i, got, want)
		}
		var neg FieldElem
		FeNeg(&neg, &fe)
		if FeIsZero(&fe) == 0 && FeIsNegative(&neg) == got {
			t.Fatalf("random %d: FeIsNegative(x) == FeIsNegative(-x) for non-zero x", i)
		}
	}
}

type invSqrtCase struct {
	label   string
	u       FieldElem
	v       FieldElem
	wantOut FieldElem
	wantOK  uint8
}

func assertInvSqrtCase(t *testing.T, tc invSqrtCase) {
	t.Helper()
	var out FieldElem
	ok := FeInvSqrt(&out, &tc.u, &tc.v)
	if ok != tc.wantOK || FeEqual(&out, &tc.wantOut) != 1 || FeIsNegative(&out) != 0 {
		t.Fatalf("%s: FeInvSqrt = (%d, %x), want (%d, %x)", tc.label, ok, fieldElemToBig(&out), tc.wantOK, fieldElemToBig(&tc.wantOut))
	}
}

func checkFeInvSqrtAliasing(t *testing.T) {
	t.Helper()
	p := goldilocksPrimeBig()
	a := bigToFieldElem(new(big.Int).Sub(p, big.NewInt(17)))
	b := bigToFieldElem(big.NewInt(25))
	var ref FieldElem
	wantOK := FeInvSqrt(&ref, &a, &b)

	aCopy, bCopy := a, b
	if ok := FeInvSqrt(&aCopy, &aCopy, &b); ok != wantOK || FeEqual(&aCopy, &ref) != 1 {
		t.Fatal("FeInvSqrt aliasing out==u mismatch")
	}
	if ok := FeInvSqrt(&bCopy, &a, &bCopy); ok != wantOK || FeEqual(&bCopy, &ref) != 1 {
		t.Fatal("FeInvSqrt aliasing out==v mismatch")
	}
	var selfRef FieldElem
	selfOK := FeInvSqrt(&selfRef, &b, &b)
	bSelf := b
	if ok := FeInvSqrt(&bSelf, &bSelf, &bSelf); ok != selfOK || FeEqual(&bSelf, &selfRef) != 1 {
		t.Fatal("FeInvSqrt aliasing out==u==v mismatch")
	}
}

func TestFeInvSqrtEdgeCases(t *testing.T) {
	var zero, one, negOne, five FieldElem
	FeZero(&zero)
	FeOne(&one)
	FeNeg(&negOne, &one)
	five[0] = 5

	assertInvSqrtCase(t, invSqrtCase{"(0, 0)", zero, zero, zero, 1})
	assertInvSqrtCase(t, invSqrtCase{"(0, 5)", zero, five, zero, 1})
	assertInvSqrtCase(t, invSqrtCase{"(1, 0)", one, zero, zero, 0})
	assertInvSqrtCase(t, invSqrtCase{"(1, 1)", one, one, negOne, 1})
	assertInvSqrtCase(t, invSqrtCase{"(-1, 1)", negOne, one, negOne, 0})

	// RFC 9496 Section 5.1 constants: sqrt(-d) and 1/sqrt(-d) for -d = 39081.
	dNeg := FieldElem{ed448DNeg}
	wantSqrt, _ := new(big.Int).SetString(
		"98944233647732219769177004876929019128417576295529901074099889598043702116001257856802131563896515373927712232092845883226922417596214", 10)
	wantInvSqrt, _ := new(big.Int).SetString(
		"315019913931389607337177038330951043522456072897266928557328499619017160722351061360252776265186336876723201881398623946864393857820716", 10)
	assertInvSqrtCase(t, invSqrtCase{"sqrt(-d)", dNeg, one, bigToFieldElem(wantSqrt), 1})
	assertInvSqrtCase(t, invSqrtCase{"invsqrt(-d)", one, dNeg, bigToFieldElem(wantInvSqrt), 1})

	checkFeInvSqrtAliasing(t)
}

func checkSingleInvSqrtRound(t *testing.T, round int, rng *rand.Rand) {
	t.Helper()
	u := randFieldElem(rng)
	v := randFieldElem(rng)
	if FeIsZero(&v) == 1 {
		FeOne(&v)
	}
	var r, r2, check, want FieldElem
	ok := FeInvSqrt(&r, &u, &v)
	if FeIsNegative(&r) != 0 {
		t.Fatalf("round %d: output r is negative", round)
	}
	FeSqr(&r2, &r)
	FeMul(&check, &v, &r2)
	want = u
	if ok == 0 {
		FeNeg(&want, &u)
	}
	if FeEqual(&check, &want) != 1 {
		t.Fatalf("round %d: ok=%d v*r^2 mismatch", round, ok)
	}
}

func checkGuaranteedSquareRound(t *testing.T, round int, rng *rand.Rand) {
	t.Helper()
	x := randFieldElem(rng)
	v := randFieldElem(rng)
	if FeIsZero(&v) == 1 {
		FeOne(&v)
	}
	var x2, uSq, r, negX FieldElem
	FeSqr(&x2, &x)
	FeMul(&uSq, &x2, &v)
	if okSq := FeInvSqrt(&r, &uSq, &v); okSq != 1 {
		t.Fatalf("round %d: guaranteed square returned ok=0", round)
	}
	FeNeg(&negX, &x)
	FeCMov(&x, &negX, FeIsNegative(&x))
	if FeEqual(&r, &x) != 1 {
		t.Fatalf("round %d: sqrt(x^2*v / v) != CT_ABS(x)", round)
	}
}

func TestFeInvSqrtRandomizedAlgebraic(t *testing.T) {
	rng := rand.New(rand.NewPCG(0xdecaf002, 0x44800002))
	for i := range 200 {
		checkSingleInvSqrtRound(t, i, rng)
		checkGuaranteedSquareRound(t, i, rng)
	}
}

func checkScReduceWideEdges(t *testing.T, lBig *big.Int) {
	t.Helper()
	var lBuf, allFF, oneBuf, highBit [112]byte
	for i := range 7 {
		binary.LittleEndian.PutUint64(lBuf[i*8:(i+1)*8], scalarOrderL[i])
	}
	for i := range allFF {
		allFF[i] = 0xFF
	}
	oneBuf[0] = 1
	highBit[111] = 0x80

	for _, tc := range []struct {
		name string
		in   [112]byte
	}{
		{"zero", [112]byte{}},
		{"one", oneBuf},
		{"L", lBuf},
		{"all_ff", allFF},
		{"top_bit", highBit},
	} {
		var got Scalar
		ScReduceWide112(&got, &tc.in)
		gotBig := scalarToBig(&got)
		wantBig := new(big.Int).Mod(leBytesToBig(tc.in[:]), lBig)
		if gotBig.Cmp(wantBig) != 0 || gotBig.Cmp(lBig) >= 0 {
			t.Fatalf("edge %s: ScReduceWide112 mismatch", tc.name)
		}
	}
}

func TestScReduceWide112(t *testing.T) {
	lBig := ed448OrderLBig()
	checkScReduceWideEdges(t, lBig)

	rng := rand.New(rand.NewPCG(0xdecaf003, 0x44800003))
	for i := range 500 {
		var in [112]byte
		for j := range 14 {
			binary.LittleEndian.PutUint64(in[j*8:(j+1)*8], rng.Uint64())
		}
		var got Scalar
		ScReduceWide112(&got, &in)
		wantBig := new(big.Int).Mod(leBytesToBig(in[:]), lBig)
		if scalarToBig(&got).Cmp(wantBig) != 0 {
			t.Fatalf("random %d: ScReduceWide112 mismatch", i)
		}
	}

	var allocIn [112]byte
	var allocOut Scalar
	if allocs := testing.AllocsPerRun(50, func() {
		ScReduceWide112(&allocOut, &allocIn)
	}); allocs != 0 {
		t.Fatalf("ScReduceWide112 allocs = %v, want 0", allocs)
	}
}

func checkExportedClearHelpers(t *testing.T, pt ProjPoint) {
	t.Helper()
	ClearProjPoint(&pt)
	cx, cy, cz := pt.Coords()
	if FeIsZero(cx) != 1 || FeIsZero(cy) != 1 || FeIsZero(cz) != 1 {
		t.Fatal("ClearProjPoint did not zero coordinates")
	}
	var k Scalar
	k[0] = 7
	ClearScalar(&k)
	if ScIsZero(&k) != 1 {
		t.Fatal("ClearScalar did not zero scalar")
	}
	fe := FieldElem{1, 2, 3, 4, 5, 6, 7, 8}
	ClearFieldElem(&fe)
	if FeIsZero(&fe) != 1 {
		t.Fatal("ClearFieldElem did not zero field element")
	}
}

func TestExportedPointAndClearHelpers(t *testing.T) {
	var id ProjPoint
	PointIdentity(&id)
	x, y, z := id.Coords()
	id2 := NewProjPoint(*x, *y, *z)
	if FeIsZero(x) != 1 || FeEqual(y, z) != 1 || !PointEqual(&id, &id2) {
		t.Fatal("PointIdentity or NewProjPoint roundtrip invalid")
	}

	var one, two Scalar
	one[0] = 1
	two[0] = 2
	var bEd, bDecaf, bAdd, bMult, dst ProjPoint
	ScalarBaseMultComb(&bEd, &one)
	PointDouble(&bDecaf, &bEd)
	PointAdd(&bAdd, &bEd, &bEd)
	PointScalarMult(&bMult, &bEd, &two)
	if !PointEqual(&bDecaf, &bAdd) || !PointEqual(&bDecaf, &bMult) {
		t.Fatal("PointDouble / PointAdd / PointScalarMult mismatch")
	}

	PointIdentity(&dst)
	PointCMov(&dst, &bDecaf, 0)
	if !PointEqual(&dst, &id) {
		t.Fatal("PointCMov(cond=0) modified dst")
	}
	PointCMov(&dst, &bDecaf, 1)
	if !PointEqual(&dst, &bDecaf) {
		t.Fatal("PointCMov(cond=1) did not copy src")
	}
	checkExportedClearHelpers(t, dst)
}
