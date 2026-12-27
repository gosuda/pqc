package mldsa

import (
	"math"
	"testing"
)

func assertMLDSAPolyBounds(t *testing.T, label string, p *poly, bounds [2]int32) {
	t.Helper()
	for n, c := range p {
		if c < bounds[0] || c > bounds[1] {
			t.Fatalf("%s coeff[%d]=%d out of [%d, %d]", label, n, c, bounds[0], bounds[1])
		}
	}
}

func TestVerifyPolyInfNormBoundaries(t *testing.T) {
	const bound int32 = 131072 - 78
	var p poly
	for i := range p {
		if i%2 == 0 {
			p[i] = bound - 1
		} else {
			p[i] = -(bound - 1)
		}
	}
	if !verifyPolyInfNorm(&p, bound) {
		t.Fatal("verifyPolyInfNorm rejected polynomial within strict bound")
	}

	badVals := []int32{bound, -bound, bound + 1, -bound - 1, math.MaxInt32, math.MinInt32}
	for _, pos := range []int{0, 127, 255} {
		for _, v := range badVals {
			bad := p
			bad[pos] = v
			if verifyPolyInfNorm(&bad, bound) {
				t.Fatalf("verifyPolyInfNorm accepted coeff[%d]=%d with bound=%d", pos, v, bound)
			}
		}
	}
}

type malformedVerifyFixture struct {
	spec  paramSpec
	pkRaw []byte
	tr    *[64]byte
	mu    *[MuSize]byte
	msg   []byte
	sig   []byte
}

func TestVerifyInternalMalformedRejection(t *testing.T) {
	var seed [SeedSize]byte
	seed[0] = 0x7A
	msg := []byte("mldsa-verified-core-boundary-check")
	sk, err := NewPrivateKey(MLDSA44(), seed[:])
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	spec, err := MLDSA44().spec()
	if err != nil {
		t.Fatal(err)
	}
	pk := sk.PublicKey()
	pkRaw := pk.Bytes()
	sig, err := sk.SignDeterministic(msg, nil)
	if err != nil {
		t.Fatal(err)
	}
	mu := computePureMu(&pk.tr, nil, msg)
	if !verifyMuInternal(spec, pkRaw, &mu, sig) {
		t.Fatal("verifyMuInternal rejected valid signature")
	}
	if !verifyExternalMuInternal(spec, pkRaw, mu[:], sig) {
		t.Fatal("verifyExternalMuInternal rejected valid signature")
	}
	if !verifyPureInternal(pureVerifyArgs{spec: spec, pkBytes: pkRaw, tr: &pk.tr, ctx: nil, msg: msg, sig: sig}) {
		t.Fatal("verifyPureInternal rejected valid signature")
	}

	assertVerifyRejectsMalformed(t, malformedVerifyFixture{
		spec: spec, pkRaw: pkRaw, tr: &pk.tr, mu: &mu, msg: msg, sig: sig,
	})
}

func fillDirtyHints(h *[maxK][256]uint8) {
	for i := range h {
		for n := range h[i] {
			h[i][n] = 0xFF
		}
	}
}

func assertHintsBinary(t *testing.T, h *[maxK][256]uint8, k int) {
	t.Helper()
	for i := range k {
		for n, v := range h[i] {
			if v > 1 {
				t.Fatalf("dirtyHints[%d][%d] = %d > 1", i, n, v)
			}
		}
	}
}

func TestDecodeSigForVerifyClearsDirtyHints(t *testing.T) {
	var seed [SeedSize]byte
	seed[0] = 0x5B
	msg := []byte("mldsa-dirty-hints-reset")
	sk, err := NewPrivateKey(MLDSA44(), seed[:])
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	spec, err := MLDSA44().spec()
	if err != nil {
		t.Fatal(err)
	}
	sig, err := sk.SignDeterministic(msg, nil)
	if err != nil {
		t.Fatal(err)
	}

	var cleanZ, dirtyZ [maxL]poly
	var cleanHints, dirtyHints [maxK][256]uint8
	if !decodeSigForVerify(spec, sig, &cleanZ, &cleanHints) {
		t.Fatal("decodeSigForVerify failed on clean buffer")
	}
	fillDirtyHints(&dirtyHints)
	if !decodeSigForVerify(spec, sig, &dirtyZ, &dirtyHints) {
		t.Fatal("decodeSigForVerify failed on dirty hints buffer")
	}
	if dirtyHints != cleanHints {
		t.Fatal("decodeSigForVerify did not reset pre-dirtied hints buffer")
	}
	assertHintsBinary(t, &dirtyHints, spec.k)
}

func assertVerifyRejectsMalformed(t *testing.T, f malformedVerifyFixture) {
	t.Helper()
	var zeroSpec paramSpec
	if verifyMuInternal(zeroSpec, f.pkRaw, f.mu, f.sig) {
		t.Fatal("verifyMuInternal accepted zero paramSpec")
	}
	if verifyMuInternal(f.spec, f.pkRaw[:len(f.pkRaw)-1], f.mu, f.sig) {
		t.Fatal("verifyMuInternal accepted truncated pk")
	}
	if verifyMuInternal(f.spec, f.pkRaw, f.mu, f.sig[:len(f.sig)-1]) {
		t.Fatal("verifyMuInternal accepted truncated sig")
	}
	if verifyExternalMuInternal(f.spec, f.pkRaw, f.mu[:MuSize-1], f.sig) {
		t.Fatal("verifyExternalMuInternal accepted short mu")
	}
	longCtx := make([]byte, 256)
	if verifyPureInternal(pureVerifyArgs{spec: f.spec, pkBytes: f.pkRaw, tr: f.tr, ctx: longCtx, msg: f.msg, sig: f.sig}) {
		t.Fatal("verifyPureInternal accepted context > 255 bytes")
	}
	var oid [11]byte
	if verifyHashInternal(hashVerifyArgs{spec: f.spec, pkBytes: f.pkRaw, tr: f.tr, ctx: longCtx, oid: &oid, digest: f.msg, sig: f.sig}) {
		t.Fatal("verifyHashInternal accepted context > 255 bytes")
	}
	badSig := append([]byte(nil), f.sig...)
	badSig[0] ^= 0x01
	if verifyMuInternal(f.spec, f.pkRaw, f.mu, badSig) {
		t.Fatal("verifyMuInternal accepted bit-flipped cTilde")
	}
}

func TestSamplePromotedBoundsAndParity(t *testing.T) {
	for b := range 256 {
		lo, hi := unpackNibbles(byte(b))
		if lo != uint8(b&0x0F) || hi != uint8(b>>4) {
			t.Fatalf("unpackNibbles(0x%02x) = (%d, %d)", b, lo, hi)
		}
	}
	for _, x := range []uint64{0, 1, 2, 3, math.MaxUint64 - 1, math.MaxUint64} {
		if got := lowBitU64(x); got != (x & 1) {
			t.Fatalf("lowBitU64(%d) = %d", x, got)
		}
	}
	checkAcceptBoundedNibbleEta2(t)
	checkAcceptBoundedNibbleEta4(t)
	checkRejNTTParity(t)
	checkRejBoundedAndBallAndMask(t)
}

func checkAcceptBoundedNibbleEta2(t *testing.T) {
	t.Helper()
	for zi := range 16 {
		z := uint8(zi)
		var p poly
		n := acceptBoundedNibble(&p, 0, z, 2)
		if z < 15 {
			want := 2 - int32(z%5)
			if n != 1 || p[0] != want || p[0] < -2 || p[0] > 2 {
				t.Fatalf("eta=2 z=%d: got (n=%d, v=%d), want (1, %d)", z, n, p[0], want)
			}
		} else if n != 0 {
			t.Fatalf("eta=2 z=15 should reject, got n=%d", n)
		}
	}
}

func checkAcceptBoundedNibbleEta4(t *testing.T) {
	t.Helper()
	for zi := range 16 {
		z := uint8(zi)
		var p poly
		n := acceptBoundedNibble(&p, 0, z, 4)
		if z < 9 {
			want := 4 - int32(z)
			if n != 1 || p[0] != want || p[0] < -4 || p[0] > 4 {
				t.Fatalf("eta=4 z=%d: got (n=%d, v=%d), want (1, %d)", z, n, p[0], want)
			}
		} else if n != 0 {
			t.Fatalf("eta=4 z=%d should reject, got n=%d", z, n)
		}
	}
}

func checkRejNTTParity(t *testing.T) {
	t.Helper()
	var rho [32]byte
	for i := range rho {
		rho[i] = byte(i*17 + 3)
	}
	cols := [4]uint8{0, 1, 2, 3}
	rows := [4]uint8{4, 5, 6, 7}
	var batch [4]poly
	rejNTTPoly4x(&rho, cols, rows, &batch)
	for lane := range 4 {
		single := rejNTTPoly(&rho, cols[lane], rows[lane])
		if batch[lane] != single {
			t.Fatalf("rejNTTPoly4x lane %d mismatch", lane)
		}
		assertMLDSAPolyBounds(t, "rejNTTPoly", &single, [2]int32{0, mldsaQ - 1})
	}
}

func checkRejBoundedAndBallAndMask(t *testing.T) {
	t.Helper()
	var rhop [64]byte
	rhop[0] = 0x5A
	for _, eta := range []int32{2, 4} {
		p := rejBoundedPoly(&rhop, 3, eta)
		assertMLDSAPolyBounds(t, "rejBoundedPoly", &p, [2]int32{-eta, eta})
	}
	for _, p := range []Parameters{MLDSA44(), MLDSA65(), MLDSA87()} {
		checkParamBallAndMask(t, p, &rhop)
	}
}

func checkParamBallAndMask(t *testing.T, p Parameters, rhop *[64]byte) {
	t.Helper()
	spec, err := p.spec()
	if err != nil {
		t.Fatal(err)
	}
	c := sampleInBall(rhop[:spec.ctildeBytes], spec.tau)
	assertMLDSAPolyBounds(t, "sampleInBall", &c, [2]int32{-1, 1})
	weight := 0
	for _, v := range c {
		if v != 0 {
			weight++
		}
	}
	if weight != spec.tau {
		t.Fatalf("sampleInBall(%s) weight=%d, want %d", spec.name, weight, spec.tau)
	}
	var y [maxL]poly
	expandMaskVec(rhop, 0, spec, &y)
	for j := range spec.l {
		assertMLDSAPolyBounds(t, "expandMaskVec", &y[j], [2]int32{-spec.gamma1 + 1, spec.gamma1})
	}
}
