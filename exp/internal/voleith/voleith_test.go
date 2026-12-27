package voleith

import (
	"bytes"
	"testing"
)

func testFieldConfigs() []Config {
	return []Config{
		{Field: Field128(), Depths: []uint8{8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8}, WitnessBits: 24},
		{Field: Field192(), Depths: []uint8{8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8}, WitnessBits: 24},
		{Field: Field256(), Depths: []uint8{8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8}, WitnessBits: 24},
	}
}

// TestHonestQuadAndLinearAllFields checks honest QuickSilver proofs enforcing
// both w[0]*w[1] + w[2] == 0 (AddQuad) and w[2] ^ expected == 0 (AddLinear).
func TestHonestQuadAndLinearAllFields(t *testing.T) {
	a, b := byte(0x57), byte(0x83)
	c := GF256Mul(a, b)
	witness := []byte{a, b, c}
	mu := []byte("voleith-honest-mu")
	rho := []byte("voleith-honest-rho")

	for _, cfg := range testFieldConfigs() {
		proof := Prove(cfg, ProveInput{Mu: mu, Rho: rho, Witness: witness}, func(ps *ProverState) {
			xa, xb, xc := ps.WitnessByte(0), ps.WitnessByte(1), ps.WitnessByte(2)
			ps.AddQuad(xa, xb, xc)
			diff := ValTag{Val: ps.Field.Add(xc.Val, ps.Field.EmbedByte(c)), Tag: xc.Tag}
			ps.AddLinear(diff)
		})
		ok := Verify(cfg, mu, proof, func(vs *VerifierState) {
			qa, qb, qc := vs.WitnessByte(0), vs.WitnessByte(1), vs.WitnessByte(2)
			vs.AddQuad(qa, qb, qc)
			diffQ := vs.Field.Add(qc, vs.Field.Mul(vs.Field.EmbedByte(c), vs.Delta))
			vs.AddLinear(diffQ)
		})
		if !ok {
			t.Fatalf("honest proof rejected for GF(2^%d)", cfg.Field.Bits())
		}
	}
}

// TestLinearViolationForgeryRejected reproduces the degree-1 a1Tilde cancellation attack
// where a cheating prover satisfies AddQuad with a fake witness, violates AddLinear (z != 0),
// and attempts to absorb chi*z into a1Tilde. Degree-2 AddLinear must reject this forgery.
func TestLinearViolationForgeryRejected(t *testing.T) {
	cfg := testFieldConfigs()[0]
	targetC := byte(0xAA)
	fakeA, fakeB := byte(0x11), byte(0x22)
	fakeC := GF256Mul(fakeA, fakeB)
	if fakeC == targetC {
		t.Fatal("test setup collision")
	}
	fakeWitness := []byte{fakeA, fakeB, fakeC}
	mu := []byte("forgery-target-mu")
	rho := []byte("forgery-rho")

	forged := buildForgedLinearProof(cfg, ProveInput{Mu: mu, Rho: rho, Witness: fakeWitness}, targetC)
	ok := Verify(cfg, mu, forged, func(vs *VerifierState) {
		qa, qb, qc := vs.WitnessByte(0), vs.WitnessByte(1), vs.WitnessByte(2)
		vs.AddQuad(qa, qb, qc)
		diffQ := vs.Field.Add(qc, vs.Field.Mul(vs.Field.EmbedByte(targetC), vs.Delta))
		vs.AddLinear(diffQ)
	})
	if ok {
		t.Fatal("SOUNDNESS FAILURE: cheating linear-cancellation forgery was accepted")
	}
}

func buildForgedLinearProof(cfg Config, in ProveInput, targetC byte) []byte {
	sec := cfg.secBytes()
	iv, trees, u0, corrs, vCols := setupProverTrees(cfg, in.Rho)
	hCom := computeHCom(sec, iv, trees)
	dCorr := make([]byte, cfg.witnessBytes())
	for i := range dCorr {
		dCorr[i] = in.Witness[i] ^ u0[i]
	}
	chall1 := computeChall1(chall1In{mu: in.Mu, hCom: hCom, corrs: corrs, dCorr: dCorr, iv: iv})
	var chall1Seed [32]byte
	_, _ = chall1.Read(chall1Seed[:sec])

	vAll := transposeVoleCols(vCols, cfg.totalVoleBits())
	ps := &ProverState{
		Field: cfg.Field, W: in.Witness, VTags: vAll[:cfg.WitnessBits],
		MaskU: extractMaskU(cfg, u0), MaskV: cfg.Field.LiftPowerBasis(vAll[cfg.WitnessBits:]),
		chiXOF: chall1,
	}
	xa, xb, xc := ps.WitnessByte(0), ps.WitnessByte(1), ps.WitnessByte(2)
	ps.AddQuad(xa, xb, xc)
	chiLin := ps.NextChallenge()
	errVal := cfg.Field.Add(xc.Val, cfg.Field.EmbedByte(targetC))
	// Attempt old degree-1 cancellation: fold chiLin*errVal into a1Tilde.
	a1Forged := cfg.Field.Add(cfg.Field.Add(ps.A1, ps.MaskU), cfg.Field.Mul(chiLin, errVal))
	a0Forged := cfg.Field.Add(cfg.Field.Add(ps.A0, ps.MaskV), cfg.Field.Mul(chiLin, xc.Tag))

	var a1Buf, a0Buf [32]byte
	cfg.Field.PutBytes(a1Buf[:sec], a1Forged)
	cfg.Field.PutBytes(a0Buf[:sec], a0Forged)
	chall2 := computeChall2(sec, chall2In{chall1Seed: chall1Seed[:sec], dCorr: dCorr, a1Bytes: a1Buf[:sec], a0Bytes: a0Buf[:sec]})
	return packProof(cfg, proofParts{iv: iv, dCorr: dCorr, corrs: corrs, a1Bytes: a1Buf[:sec], chall2: chall2, trees: trees})
}

// TestDCorrBoundIntoChall1 verifies that changing the witness commitment dCorr alters
// the Fiat-Shamir QuickSilver batching challenges derived from chall1.
func TestDCorrBoundIntoChall1(t *testing.T) {
	iv := []byte("0123456789abcdef")
	mu := []byte("mu")
	hCom := []byte("hcom")
	d1 := []byte{1, 2, 3}
	d2 := []byte{1, 2, 4}

	x1 := computeChall1(chall1In{mu: mu, hCom: hCom, dCorr: d1, iv: iv})
	x2 := computeChall1(chall1In{mu: mu, hCom: hCom, dCorr: d2, iv: iv})
	var b1, b2 [32]byte
	_, _ = x1.Read(b1[:])
	_, _ = x2.Read(b2[:])
	if bytes.Equal(b1[:], b2[:]) {
		t.Fatal("chall1 did not bind dCorr")
	}
}
