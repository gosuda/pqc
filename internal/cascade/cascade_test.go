package cascade_test

import (
	"bytes"
	"errors"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/boxaead"
	"gosuda.org/pqc/internal/cascade"
	"gosuda.org/pqc/internal/wire"
	"gosuda.org/pqc/kem/mlkem"
)

func mlkem1024Stage() pqc.StageKEM {
	params := mlkem.MLKEM1024()
	return pqc.StageKEM{
		Name:           params.String(),
		SeedSize:       mlkem.SeedSize,
		PublicKeySize:  params.PublicKeySize(),
		CiphertextSize: params.CiphertextSize(),
		SharedKeySize:  params.SharedKeySize(),
		DerivePublicKey: func(seed []byte) ([]byte, error) {
			sk, err := mlkem.NewPrivateKey(params, seed)
			if err != nil {
				return nil, err
			}
			defer sk.Destroy()
			return sk.PublicKey().Bytes(), nil
		},
		ExpandPrivateKey: func(seed []byte) (any, error) {
			return mlkem.NewPrivateKey(params, seed)
		},
		DestroyPrivateKey: func(sk any) {
			if k, ok := sk.(*mlkem.PrivateKey); ok {
				k.Destroy()
			}
		},
		Encapsulate: func(pk []byte) ([]byte, []byte, error) {
			pub, err := mlkem.NewPublicKey(params, pk)
			if err != nil {
				return nil, nil, err
			}
			ss, ct := pub.Encapsulate()
			return ss, ct, nil
		},
		Decapsulate: func(sk any, ct []byte) ([]byte, error) {
			k, ok := sk.(*mlkem.PrivateKey)
			if !ok {
				return nil, pqc.ErrInvalidKey
			}
			return k.Decapsulate(ct)
		},
	}
}

func TestCascadeTwoStageAllCurvesAndPSK(t *testing.T) {
	suites := []struct {
		id  pqc.SuiteID
		psk bool
	}{
		{pqc.SuiteSealBoxX448MLKEM1024AEGIS256, false},
		{pqc.SuiteSealBoxP384MLKEM1024AES256GCM, false},
		{pqc.SuiteSealBoxP521MLKEM1024AEGIS256, false},
		{pqc.SuiteSealBoxX448MLKEM1024XChaCha, false},
		{pqc.SuiteAuthBoxPSKX448MLKEM1024AEGIS256, true},
		{pqc.SuiteAuthBoxPSKP384MLKEM1024AES256GCM, true},
	}
	stage1 := mlkem1024Stage()

	for _, tc := range suites {
		spec, ok := pqc.LookupSuiteSpec(tc.id)
		if !ok {
			t.Fatalf("missing spec %#04x", uint16(tc.id))
		}
		prof := cascade.Profile{
			Spec:      spec,
			Classical: spec.ClassicalKEM,
			AEAD:      spec.AEAD,
			Stages:    []pqc.StageKEM{stage1},
		}
		sk, err := cascade.GeneratePrivateKey(prof)
		if err != nil {
			t.Fatalf("%s GeneratePrivateKey: %v", spec.Name, err)
		}
		defer sk.Destroy()

		// Deterministic seed roundtrip.
		seed, err := sk.MasterSeed()
		if err != nil {
			t.Fatalf("%s MasterSeed: %v", spec.Name, err)
		}
		sk2, err := cascade.ExpandPrivateKey(prof, seed[:])
		if err != nil {
			t.Fatalf("%s ExpandPrivateKey: %v", spec.Name, err)
		}
		defer sk2.Destroy()
		if !sk.Equal(sk2) || !sk.PublicKey().Equal(sk2.PublicKey()) {
			t.Fatalf("%s deterministic expansion mismatch", spec.Name)
		}

		hdr := wire.EncodeFixedHeader(wire.FixedHeader{
			Version: pqc.WireVersion,
			Kind:    spec.SingleKind,
			SuiteID: spec.ID,
			Flags:   spec.RequiredFlags,
		})
		hp := cascade.HeaderParams{
			Header9: hdr[:],
			UserAAD: []byte("test-aad"),
		}
		if tc.psk {
			hp.PSK = bytes.Repeat([]byte{0x5A}, 32)
			hp.PSKID = []byte("psk-id-1")
		}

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

		// Tamper test: flip a byte inside encrypted Stage 1 ciphertext.
		badEnc := append([]byte(nil), sr.Enc...)
		badEnc[len(badEnc)-1] ^= 0x01
		if _, err := cascade.OpenHeader(sk, badEnc, hp); !errors.Is(err, pqc.ErrOpenFailed) {
			t.Fatalf("%s tampered enc got %v, want ErrOpenFailed", spec.Name, err)
		}

		// PSK wrong-PSK gating test.
		if tc.psk {
			wrongHP := hp
			wrongHP.PSK = bytes.Repeat([]byte{0xA5}, 32)
			if _, err := cascade.OpenHeader(sk, sr.Enc, wrongHP); !errors.Is(err, pqc.ErrOpenFailed) {
				t.Fatalf("%s wrong PSK got %v, want ErrOpenFailed", spec.Name, err)
			}
		}

		// DEM single-shot roundtrip.
		pt := []byte("serial cascaded hybrid payload")
		ct, err := boxaead.SealSingle(boxaead.Op{
			AEADID: spec.AEAD,
			Key:    &sr.DEMKey,
			Nonce:  sr.DEMNonce,
			AAD:    sr.TranscriptHash[:],
		}, nil, pt)
		if err != nil {
			t.Fatalf("%s SealSingle: %v", spec.Name, err)
		}
		gotPT, err := boxaead.OpenSingle(boxaead.Op{
			AEADID: spec.AEAD,
			Key:    &or.DEMKey,
			Nonce:  or.DEMNonce,
			AAD:    or.TranscriptHash[:],
		}, nil, ct)
		if err != nil || !bytes.Equal(gotPT, pt) {
			t.Fatalf("%s OpenSingle failed: (%x, %v)", spec.Name, gotPT, err)
		}
	}
}

func TestCascadeThreeStageRoundTrip(t *testing.T) {
	// Test 3-stage X448 -> ML-KEM-1024 -> ML-KEM-1024 with a synthetic Spec matching exact sizes.
	st := mlkem1024Stage()
	spec := pqc.SuiteSpec{
		ID:            0xE999,
		Name:          "Test-3Stage",
		SingleKind:    pqc.KindSealBox,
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
		Stages:    []pqc.StageKEM{st, st},
	}
	sk, err := cascade.GeneratePrivateKey(prof)
	if err != nil {
		t.Fatalf("3-stage GeneratePrivateKey: %v", err)
	}
	defer sk.Destroy()

	hp := cascade.HeaderParams{
		Header9: []byte("GPQC\x01\x03\xE9\x99\x00"),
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
