package cascade

import (
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/kem/mlkem"
)

func TestDestroyZeroesAllSecretFields(t *testing.T) {
	spec, ok := pqc.LookupSuiteSpec(pqc.SuiteSealBoxX448MLKEM1024AEGIS256)
	if !ok {
		t.Fatal("SuiteSealBoxX448MLKEM1024AEGIS256 missing")
	}
	params := mlkem.MLKEM1024()
	prof := Profile{
		Spec:      spec,
		Classical: spec.ClassicalKEM,
		AEAD:      spec.AEAD,
		Stages: []pqc.StageKEM{{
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
			ExpandPrivateKey:  func(seed []byte) (any, error) { return mlkem.NewPrivateKey(params, seed) },
			DestroyPrivateKey: func(sk any) { sk.(*mlkem.PrivateKey).Destroy() },
			Encapsulate: func(pk []byte) ([]byte, []byte, error) {
				pub, err := mlkem.NewPublicKey(params, pk)
				if err != nil {
					return nil, nil, err
				}
				ss, ct := pub.Encapsulate()
				return ss, ct, nil
			},
			Decapsulate: func(sk any, ct []byte) ([]byte, error) { return sk.(*mlkem.PrivateKey).Decapsulate(ct) },
		}},
	}
	sk, err := GeneratePrivateKey(prof)
	if err != nil {
		t.Fatalf("GeneratePrivateKey: %v", err)
	}
	sr, err := SealHeader(sk.PublicKey(), HeaderParams{Header9: make([]byte, 9)})
	if err != nil {
		t.Fatalf("SealHeader: %v", err)
	}
	or, err := OpenHeader(sk, sr.Enc, HeaderParams{Header9: make([]byte, 9)})
	if err != nil {
		t.Fatalf("OpenHeader: %v", err)
	}

	sr.Destroy()
	or.Destroy()
	sk.Destroy()

	for i, b := range sk.masterSeed {
		if b != 0 {
			t.Fatalf("sk.masterSeed[%d] = %#x after Destroy", i, b)
		}
	}
	for i, b := range sr.DEMKey {
		if b != 0 || sr.State.ck[i] != 0 || sr.State.h[i] != 0 || or.DEMKey[i] != 0 || or.State.ck[i] != 0 || or.State.h[i] != 0 {
			t.Fatalf("cascade result secret byte %d not zeroed after Destroy", i)
		}
	}
	if sk.x448SK != nil || sk.ecdhSK != nil || !sk.destroyed {
		t.Fatal("sk component handles not cleared or destroyed unset")
	}
}
