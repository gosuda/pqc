package mceliece_test

import (
	"bytes"
	"errors"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/kem/mceliece"
)

func TestSecurity(t *testing.T) {
	cases := []struct {
		p    mceliece.Parameters
		cat  pqc.Category
		bits int
	}{
		{mceliece.McEliece348864(), pqc.Category1, 128},
		{mceliece.McEliece348864f(), pqc.Category1, 128},
		{mceliece.McEliece460896(), pqc.Category3, 192},
		{mceliece.McEliece460896f(), pqc.Category3, 192},
		{mceliece.McEliece6688128(), pqc.Category5, 256},
		{mceliece.McEliece6688128f(), pqc.Category5, 256},
		{mceliece.McEliece6960119(), pqc.Category5, 256},
		{mceliece.McEliece6960119f(), pqc.Category5, 256},
		{mceliece.McEliece8192128(), pqc.Category5, 256},
		{mceliece.McEliece8192128f(), pqc.Category5, 256},
	}
	for _, tc := range cases {
		var kem pqc.KEM = tc.p
		want := pqc.Security{
			Category:      tc.cat,
			IND:           pqc.INDCCA2,
			Reject:        pqc.RejectImplicit,
			ClassicalBits: tc.bits,
			ConstantTime:  true,
			FIPS:          pqc.FIPSNone,
			Status:        pqc.StatusFinal,
			Assumptions:   pqc.AssumptionCode,
			Attrs:         pqc.AttrZeroDFR | pqc.AttrHonBindKCT | pqc.AttrMalBindKCT,
		}
		if got := kem.Security(); got != want {
			t.Fatalf("%s Security = %+v, want %+v", kem.Name(), got, want)
		}
	}
	if (mceliece.Parameters{}).Security() != (pqc.Security{}) {
		t.Fatal("zero Parameters returned non-zero Security")
	}
}

func TestKEMInterface(t *testing.T) {
	var kem pqc.KEM = mceliece.McEliece348864()
	dec, err := kem.GenerateKey()
	if err != nil {
		t.Fatalf("GenerateKey: %v", err)
	}
	pk := dec.PublicKey()
	if err := kem.ValidatePublicKey(pk); err != nil {
		dec.Destroy()
		t.Fatalf("ValidatePublicKey: %v", err)
	}
	ss1, ct, err := kem.Encapsulate(pk)
	if err != nil {
		dec.Destroy()
		t.Fatalf("Encapsulate: %v", err)
	}
	ss2, err := dec.Decapsulate(ct)
	dec.Destroy()
	if err != nil || !bytes.Equal(ss1, ss2) {
		t.Fatalf("Decapsulate mismatch: err=%v", err)
	}
	if _, err := dec.Decapsulate(ct); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("destroyed Decapsulate err = %v, want ErrKeyDestroyed", err)
	}
}
