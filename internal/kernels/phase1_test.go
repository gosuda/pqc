package kernels_test

import (
	"testing"

	"gosuda.org/pqc/internal/kernels"
)

func TestMLKEMNTTAndBaseMulMatchesSchoolbook(t *testing.T) {
	var a, b, ah, bh, ch [256]int16
	for i := range 256 {
		a[i] = int16((i*37 + 13) % 3329)
		b[i] = int16((i*91 + 7) % 3329)
	}
	var want [256]int32
	for i := range 256 {
		for j := range 256 {
			prod := int32(a[i]) * int32(b[j])
			if i+j < 256 {
				want[i+j] += prod
			} else {
				want[i+j-256] -= prod
			}
		}
	}
	for i := range 256 {
		want[i] = ((want[i] % 3329) + 3329) % 3329
	}

	ah, bh = a, b
	kernels.MLKEMNTT(&ah)
	kernels.MLKEMNTT(&bh)
	kernels.MLKEMBaseMulAccum(&ch, &ah, &bh)
	kernels.MLKEMINTT(&ch)
	for i := range 256 {
		got := int32(kernels.MLKEMCanonicalize(ch[i]))
		if got != want[i] {
			t.Fatalf("MLKEM NTT mul coeff[%d] = %d, want %d", i, got, want[i])
		}
	}
}

func TestMLKEMEncodeDecode12Canonical(t *testing.T) {
	var poly, dec [256]int16
	var enc [384]byte
	for i := range 256 {
		poly[i] = int16((i * 17) % 3329)
	}
	kernels.MLKEMPolyEncode12(&enc, &poly)
	if ok := kernels.MLKEMPolyDecode12(&dec, &enc); ok != 1 {
		t.Fatal("canonical encoded poly rejected by MLKEMPolyDecode12")
	}
	if dec != poly {
		t.Fatal("MLKEMPolyDecode12 round-trip mismatch")
	}
	enc[0] = 0x01
	enc[1] = (enc[1] & 0xF0) | 0x0D
	if ok := kernels.MLKEMPolyDecode12(&dec, &enc); ok != 0 {
		t.Fatal("non-canonical coeff 3329 accepted by MLKEMPolyDecode12")
	}
}

func TestMLKEMCompressDecompressExhaustive(t *testing.T) {
	for x := range uint16(3329) {
		checkMLKEMCompressAt(t, x)
	}
	checkMLKEMDecompressAll(t)
}

func checkMLKEMCompressAt(t *testing.T, x uint16) {
	t.Helper()
	if got, want := kernels.Compress1(x), uint8(((uint32(x)*4+3329)/6658)&1); got != want {
		t.Fatalf("Compress1(%d) = %d, want %d", x, got, want)
	}
	if got, want := kernels.Compress5(x), uint8(((uint32(x)*64+3329)/6658)&31); got != want {
		t.Fatalf("Compress5(%d) = %d, want %d", x, got, want)
	}
	if got, want := kernels.Compress10(x), uint16(((uint64(x)*2048+3329)/6658)&1023); got != want {
		t.Fatalf("Compress10(%d) = %d, want %d", x, got, want)
	}
	if got, want := kernels.Compress11(x), uint16(((uint64(x)*4096+3329)/6658)&2047); got != want {
		t.Fatalf("Compress11(%d) = %d, want %d", x, got, want)
	}
}

func checkMLKEMDecompressAll(t *testing.T) {
	t.Helper()
	if kernels.Decompress1(0) != 0 || kernels.Decompress1(1) != 1665 {
		t.Fatal("Decompress1 mismatch")
	}
	checkDecompressSmall(t)
	checkDecompressLarge(t)
}

func checkDecompressSmall(t *testing.T) {
	t.Helper()
	for y := range uint8(16) {
		if got, want := kernels.Decompress4(y), uint16((uint32(y)*3329+8)>>4); got != want {
			t.Fatalf("Decompress4(%d) = %d, want %d", y, got, want)
		}
	}
	for y := range uint8(32) {
		if got, want := kernels.Decompress5(y), uint16((uint32(y)*3329+16)>>5); got != want {
			t.Fatalf("Decompress5(%d) = %d, want %d", y, got, want)
		}
	}
}

func checkDecompressLarge(t *testing.T) {
	t.Helper()
	for y := range uint16(1024) {
		if got, want := kernels.Decompress10(y), uint16((uint32(y)*3329+512)>>10); got != want {
			t.Fatalf("Decompress10(%d) = %d, want %d", y, got, want)
		}
	}
	for y := range uint16(2048) {
		if got, want := kernels.Decompress11(y), uint16((uint32(y)*3329+1024)>>11); got != want {
			t.Fatalf("Decompress11(%d) = %d, want %d", y, got, want)
		}
	}
}

func TestMLDSANTTMatchesSchoolbook(t *testing.T) {
	const q = 8380417
	var a, b, ah, bh, ch [256]int32
	for i := range 256 {
		a[i] = int32((i*12345 + 99) % q)
		b[i] = int32((i*54321 + 77) % q)
	}
	var want [256]int64
	for i := range 256 {
		for j := range 256 {
			prod := int64(a[i]) * int64(b[j])
			if i+j < 256 {
				want[i+j] += prod
			} else {
				want[i+j-256] -= prod
			}
		}
	}
	for i := range 256 {
		want[i] = ((want[i] % q) + q) % q
	}

	ah, bh = a, b
	kernels.MLDSANTT(&ah)
	kernels.MLDSANTT(&bh)
	kernels.MLDSAPointwiseMontAccum(&ch, &ah, &bh)
	for i := range 256 {
		ch[i] = kernels.MLDSAReduce32(ch[i])
	}
	kernels.MLDSAINTT(&ch)
	for i := range 256 {
		got := int64(kernels.MLDSAFreeze(ch[i]))
		if got != want[i] {
			t.Fatalf("MLDSA NTT mul coeff[%d] = %d, want %d", i, got, want[i])
		}
	}
}

func TestMLDSAINTTWorstCaseReducedInputNoOverflow(t *testing.T) {
	const q = int64(8380417)
	// Simulate 7 accumulated pointwise products (l=7 for ML-DSA-87), each up to q,
	// then reduced via MLDSAReduce32 before MLDSAINTT, and compare against exact int64 INTT.
	var p [256]int32
	for i := range 256 {
		val := int32(7 * 4190208)
		if i&1 == 1 {
			val = -val
		}
		p[i] = kernels.MLDSAReduce32(val)
	}
	// Reference: round-trip through MLDSANTT after MLDSAINTT recovers original residues mod q.
	orig := p
	kernels.MLDSAINTT(&p)
	for i := range 256 {
		p[i] = int32(kernels.MLDSAFreeze(p[i]))
	}
	kernels.MLDSANTT(&p)
	for i := range 256 {
		// MLDSAINTT multiplied by R (2^32 mod q); divide out R by multiplying by R^-1 mod q via Montgomery.
		got := kernels.MLDSAFreeze(kernels.MLDSAMontgomeryReduce(int64(p[i])))
		want := uint32(((int64(orig[i]) % q) + q) % q)
		if got != want {
			t.Fatalf("worst-case INTT->NTT coeff[%d] = %d, want %d", i, got, want)
		}
	}
}

func TestMLDSAReduce32AndMontgomeryExactBounds(t *testing.T) {
	checkMLDSAReduce32Bounds(t)
	checkMLDSAMontgomeryBounds(t)
}

func checkMLDSAReduce32Bounds(t *testing.T) {
	t.Helper()
	const q = int64(8380417)
	if got := kernels.MLDSAReduce32(-2143289344); got != -6283009 {
		t.Fatalf("MLDSAReduce32(-2143289344) = %d, want -6283009", got)
	}
	for _, a := range []int32{-2147483648, -2143289344, -8380417, -1, 0, 1, 8380417, 2143289343} {
		r := kernels.MLDSAReduce32(a)
		if r < -6283009 || r > 6283008 {
			t.Fatalf("MLDSAReduce32(%d) = %d out of [-6283009, 6283008]", a, r)
		}
		if (((int64(r)-int64(a))%q)+q)%q != 0 {
			t.Fatalf("MLDSAReduce32(%d) = %d not congruent mod q", a, r)
		}
	}
}

func checkMLDSAMontgomeryBounds(t *testing.T) {
	t.Helper()
	const q = int64(8380417)
	const montMin = int64(-17996808470921216)
	const montMax = int64(17996808470921215)
	for _, a := range []int64{montMin, montMin + 1, -q, -1, 0, 1, q, montMax - 1, montMax} {
		r := kernels.MLDSAMontgomeryReduce(a)
		if r < -8380416 || r > 8380416 {
			t.Fatalf("MLDSAMontgomeryReduce(%d) = %d out of [-8380416, 8380416]", a, r)
		}
		lhs := ((int64(r)*(1<<32))%q + q) % q
		rhs := ((a % q) + q) % q
		if lhs != rhs {
			t.Fatalf("MLDSAMontgomeryReduce(%d) = %d fails congruence", a, r)
		}
	}
}

func TestMLDSADecomposeAndHintsBoundaries(t *testing.T) {
	boundaries := []uint32{
		0, 1, 4095, 4096, 4097,
		95231, 95232, 95233, 190463, 190464, 190465,
		261887, 261888, 261889, 523775, 523776, 523777,
		8118527, 8118528, 8118529,
		8285183, 8285184, 8285185,
		8380415, 8380416,
	}
	for _, r := range boundaries {
		checkMLDSADecomposeAt(t, r)
	}
}

type decomposeSpec struct {
	name      string
	gamma2    int64
	m         uint32
	wrapStart uint32
	decomp    func(uint32) (uint32, int32)
	useHint   func(uint8, uint32) uint32
}

func checkMLDSADecomposeAt(t *testing.T, r uint32) {
	t.Helper()
	a1, a0 := kernels.MLDSAPower2Round(r)
	if int32(a1<<13)+a0 != int32(r) || a0 <= -4096 || a0 > 4096 {
		t.Fatalf("Power2Round(%d) = (%d, %d) invalid", r, a1, a0)
	}
	checkDecomposeSpec(t, r, decomposeSpec{
		name: "95232", gamma2: 95232, m: 44, wrapStart: 8285185,
		decomp: kernels.MLDSADecompose95232, useHint: kernels.MLDSAUseHint95232,
	})
	checkDecomposeSpec(t, r, decomposeSpec{
		name: "261888", gamma2: 261888, m: 16, wrapStart: 8118529,
		decomp: kernels.MLDSADecompose261888, useHint: kernels.MLDSAUseHint261888,
	})
}

func checkDecomposeSpec(t *testing.T, r uint32, sp decomposeSpec) {
	t.Helper()
	const q = int64(8380417)
	r1, r0 := sp.decomp(r)
	if r1 >= sp.m || int64(r0) < -sp.gamma2 || int64(r0) > sp.gamma2 {
		t.Fatalf("Decompose%s(%d) = (%d, %d) out of range", sp.name, r, r1, r0)
	}
	recon := ((int64(r1)*2*sp.gamma2+int64(r0))%q + q) % q
	if recon != int64(r) {
		t.Fatalf("Decompose%s(%d) = (%d, %d) reconstructs %d", sp.name, r, r1, r0, recon)
	}
	sp.checkWrapAndHint(t, r, r1, r0)
}

func (sp decomposeSpec) checkWrapAndHint(t *testing.T, r, r1 uint32, r0 int32) {
	t.Helper()
	const q = int64(8380417)
	if r >= sp.wrapStart && (r1 != 0 || r0 != int32(int64(r)-q)) {
		t.Fatalf("Decompose%s(%d) wrap mismatch: (%d, %d)", sp.name, r, r1, r0)
	}
	if sp.useHint(0, r) != r1 {
		t.Fatalf("UseHint%s(0, %d) != %d", sp.name, r, r1)
	}
	want1 := (r1 + sp.m - 1) % sp.m
	if r0 > 0 {
		want1 = (r1 + 1) % sp.m
	}
	if got := sp.useHint(1, r); got != want1 {
		t.Fatalf("UseHint%s(1, %d) = %d, want %d", sp.name, r, got, want1)
	}
}

func TestPhase1KernelsZeroAlloc(t *testing.T) {
	var p16 [256]int16
	var p32 [256]int32
	if allocs := testing.AllocsPerRun(50, func() {
		kernels.MLKEMNTT(&p16)
		kernels.MLKEMINTT(&p16)
		kernels.MLDSANTT(&p32)
		kernels.MLDSAINTT(&p32)
	}); allocs != 0 {
		t.Fatalf("NTT/INTT allocs = %v, want 0", allocs)
	}
}
