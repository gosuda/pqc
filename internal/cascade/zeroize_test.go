package cascade

import (
	"testing"

	"gosuda.org/pqc"
)

func assertZero32(t *testing.T, name string, buf [32]byte) {
	t.Helper()
	for i, b := range buf {
		if b != 0 {
			t.Fatalf("%s[%d] = %#x after Destroy", name, i, b)
		}
	}
}

func TestDestroyZeroesAllSecretFields(t *testing.T) {
	spec, ok := pqc.LookupSuiteSpec(pqc.SuiteSealBoxX448MLKEM1024AEGIS256)
	if !ok {
		t.Fatal("SuiteSealBoxX448MLKEM1024AEGIS256 missing")
	}
	prof := Profile{
		Spec: spec, Classical: spec.ClassicalKEM, AEAD: spec.AEAD, Stages: []pqc.StageKEM{MLKEM1024Stage()},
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

	assertZero32(t, "sk.masterSeed", sk.masterSeed)
	assertZero32(t, "sr.DEMKey", sr.DEMKey)
	assertZero32(t, "sr.State.ck", sr.State.ck)
	assertZero32(t, "sr.State.h", sr.State.h)
	assertZero32(t, "or.DEMKey", or.DEMKey)
	assertZero32(t, "or.State.ck", or.State.ck)
	assertZero32(t, "or.State.h", or.State.h)
	if sk.x448SK != nil || sk.ecdhSK != nil || !sk.destroyed {
		t.Fatal("sk component handles not cleared or destroyed unset")
	}
}
