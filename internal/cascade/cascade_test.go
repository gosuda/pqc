package cascade_test

import (
	"bytes"
	"encoding/binary"
	"errors"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/boxaead"
	"gosuda.org/pqc/internal/cascade"
	"gosuda.org/pqc/internal/wire"
	"gosuda.org/pqc/kem/mlkem"
)

type twoStageCase struct {
	id        pqc.SuiteID
	mode      pqc.Mode
	psk       bool
	chunkSize uint32
}

func TestCascadeTwoStageAllCurvesAndPSK(t *testing.T) {
	suites := []twoStageCase{
		{pqc.SuiteSealBoxX448MLKEM1024AEGIS256, pqc.ModeSingle, false, 0},
		{pqc.SuiteSealBoxP521MLKEM1024XAES256GCM, pqc.ModeSingle, false, 0},
		{pqc.SuiteSealBoxX448MLKEM1024AEGIS256, pqc.ModeSinglePSK, true, 0},
		{pqc.SuiteSealBoxP521MLKEM1024XAES256GCM, pqc.ModeSinglePSK, true, 0},
		{pqc.SuiteSealBoxX448MLKEM1024AEGIS256, pqc.ModeStreamPSK, true, 65536},
		{pqc.SuiteSealBoxP521MLKEM1024XAES256GCM, pqc.ModeStreamPSK, true, 65536},
	}
	stage1 := mlkem.MLKEM1024()
	for _, tc := range suites {
		verifyTwoStageSuite(t, tc, stage1)
	}
}

func verifyTwoStageSuite(t *testing.T, tc twoStageCase, stage1 pqc.KEM) {
	t.Helper()
	spec, ok := pqc.LookupSuiteSpec(tc.id)
	if !ok {
		t.Fatalf("missing spec %#04x", uint16(tc.id))
	}
	prof := cascade.Profile{
		Spec: spec, Classical: spec.ClassicalKEM, AEAD: spec.AEAD, Stages: []pqc.KEM{stage1},
	}
	sk, err := cascade.GeneratePrivateKey(prof)
	if err != nil {
		t.Fatalf("%s GeneratePrivateKey: %v", spec.Name, err)
	}
	defer sk.Destroy()

	verifyDeterministicExpansion(t, prof, sk)
	verifyHeaderAndDEMRoundTrip(t, spec, sk, tc)
}

func verifyDeterministicExpansion(t *testing.T, prof cascade.Profile, sk *cascade.PrivateKey) {
	t.Helper()
	seed, err := sk.MasterSeed()
	if err != nil {
		t.Fatalf("%s MasterSeed: %v", prof.Spec.Name, err)
	}
	sk2, err := cascade.ExpandPrivateKey(prof, seed[:])
	if err != nil {
		t.Fatalf("%s ExpandPrivateKey: %v", prof.Spec.Name, err)
	}
	defer sk2.Destroy()
	if !sk.Equal(sk2) || !sk.PublicKey().Equal(sk2.PublicKey()) {
		t.Fatalf("%s deterministic expansion mismatch", prof.Spec.Name)
	}
}

func buildHeaderParams(spec pqc.SuiteSpec, tc twoStageCase) cascade.HeaderParams {
	hdr := wire.EncodeStartHeader(wire.StartHeader{
		Version: pqc.WireVersion, Mode: tc.mode, SuiteID: spec.ID,
	})
	hp := cascade.HeaderParams{Header2: hdr[:], UserAAD: []byte("test-aad")}
	if tc.psk {
		hp.PSK = bytes.Repeat([]byte{0x5A}, 32)
	}
	if tc.chunkSize != 0 {
		var cs [4]byte
		binary.BigEndian.PutUint32(cs[:], tc.chunkSize)
		hp.ChunkSize = cs[:]
	}
	return hp
}

func verifyHeaderAndDEMRoundTrip(t *testing.T, spec pqc.SuiteSpec, sk *cascade.PrivateKey, tc twoStageCase) {
	t.Helper()
	hp := buildHeaderParams(spec, tc)
	sr, err := cascade.SealHeader(sk.PublicKey(), hp)
	if err != nil {
		t.Fatalf("%s SealHeader: %v", spec.Name, err)
	}
	defer sr.Destroy()

	or, err := cascade.OpenHeader(sk, sr.Enc, hp)
	if err != nil {
		t.Fatalf("%s OpenHeader: %v", spec.Name, err)
	}
	defer or.Destroy()

	if sr.DEMKey != or.DEMKey || !bytes.Equal(sr.DEMNonce, or.DEMNonce) || sr.TranscriptHash != or.TranscriptHash {
		t.Fatalf("%s DEM key/nonce/transcript mismatch", spec.Name)
	}
	if tc.chunkSize != 0 {
		k1, n1 := sr.State.DeriveStreamRoot()
		k2, n2 := or.State.DeriveStreamRoot()
		if k1 != k2 || n1 != n2 {
			t.Fatalf("%s stream root mismatch", spec.Name)
		}
	}
	verifyTamperAndDEM(t, cascadeRoundTripData{spec: spec, sk: sk, hp: hp, sr: sr, or: or})
}

type cascadeRoundTripData struct {
	spec pqc.SuiteSpec
	sk   *cascade.PrivateKey
	hp   cascade.HeaderParams
	sr   cascade.SealResult
	or   cascade.OpenResult
}

func verifyTamperAndDEM(t *testing.T, d cascadeRoundTripData) {
	t.Helper()
	badEnc := append([]byte(nil), d.sr.Enc...)
	badEnc[len(badEnc)-1] ^= 0x01
	if _, err := cascade.OpenHeader(d.sk, badEnc, d.hp); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("%s tampered enc got %v, want ErrOpenFailed", d.spec.Name, err)
	}
	if len(d.hp.PSK) > 0 {
		wrongHP := d.hp
		wrongHP.PSK = bytes.Repeat([]byte{0xA5}, 32)
		if _, err := cascade.OpenHeader(d.sk, d.sr.Enc, wrongHP); !errors.Is(err, pqc.ErrOpenFailed) {
			t.Fatalf("%s wrong PSK got %v, want ErrOpenFailed", d.spec.Name, err)
		}
	}
	if len(d.hp.ChunkSize) > 0 {
		wrongCS := d.hp
		wrongCS.ChunkSize = []byte{0x00, 0x00, 0x10, 0x00}
		if _, err := cascade.OpenHeader(d.sk, d.sr.Enc, wrongCS); !errors.Is(err, pqc.ErrOpenFailed) {
			t.Fatalf("%s wrong ChunkSize got %v, want ErrOpenFailed", d.spec.Name, err)
		}
	}
	pt := []byte("serial cascaded hybrid payload")
	ct, err := boxaead.SealSingle(boxaead.Op{
		AEADID: d.spec.AEAD, Key: &d.sr.DEMKey, Nonce: d.sr.DEMNonce, AAD: d.sr.TranscriptHash[:],
	}, nil, pt)
	if err != nil {
		t.Fatalf("%s SealSingle: %v", d.spec.Name, err)
	}
	gotPT, err := boxaead.OpenSingle(boxaead.Op{
		AEADID: d.spec.AEAD, Key: &d.or.DEMKey, Nonce: d.or.DEMNonce, AAD: d.or.TranscriptHash[:],
	}, nil, ct)
	if err != nil || !bytes.Equal(gotPT, pt) {
		t.Fatalf("%s OpenSingle failed: (%x, %v)", d.spec.Name, gotPT, err)
	}
}

func TestCascadeThreeStageRoundTrip(t *testing.T) {
	// Test 3-stage X448 -> ML-KEM-1024 -> ML-KEM-1024 with a synthetic v3 Spec matching exact sizes.
	st := mlkem.MLKEM1024()
	spec := pqc.SuiteSpec{
		ID:            0x00E9,
		Name:          "Test-3Stage",
		Family:        pqc.FamilySealBox,
		ClassicalKEM:  pqc.ClassicalKEMX448,
		StageCount:    3,
		KDFAlgID:      pqc.KDFIDSHAKE256,
		AEAD:          pqc.AEADAEGIS256CMT,
		EncOrSaltSize: 56 + 1568 + 1568 + 64,
		KEMPKSize:     56 + 1568 + 1568,
		KEMSKSize:     32,
		TagSize:       32,
	}
	prof := cascade.Profile{
		Spec:      spec,
		Classical: pqc.ClassicalKEMX448,
		AEAD:      pqc.AEADAEGIS256CMT,
		Stages:    []pqc.KEM{st, st},
	}
	sk, err := cascade.GeneratePrivateKey(prof)
	if err != nil {
		t.Fatalf("3-stage GeneratePrivateKey: %v", err)
	}
	defer sk.Destroy()

	hp := cascade.HeaderParams{
		Header2: []byte{0x30, 0xE9},
		UserAAD: []byte("three-stage-aad"),
	}
	sr, err := cascade.SealHeader(sk.PublicKey(), hp)
	if err != nil {
		t.Fatalf("3-stage SealHeader: %v", err)
	}
	defer sr.Destroy()

	or, err := cascade.OpenHeader(sk, sr.Enc, hp)
	if err != nil {
		t.Fatalf("3-stage OpenHeader: %v", err)
	}
	defer or.Destroy()

	if sr.DEMKey != or.DEMKey || !bytes.Equal(sr.DEMNonce, or.DEMNonce) || sr.TranscriptHash != or.TranscriptHash {
		t.Fatalf("3-stage DEM key/nonce/transcript mismatch")
	}

	// Tamper Stage 1 inner tag/ciphertext.
	bad := append([]byte(nil), sr.Enc...)
	bad[56+100] ^= 0x80
	if _, err := cascade.OpenHeader(sk, bad, hp); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("3-stage tamper got %v, want ErrOpenFailed", err)
	}
}
