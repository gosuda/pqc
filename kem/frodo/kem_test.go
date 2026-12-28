package frodo_test

import (
	"bytes"
	"errors"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/kem/frodo"
)

func TestSecurity(t *testing.T) {
	cases := []struct {
		p    frodo.Parameters
		cat  pqc.Category
		bits int
	}{
		{frodo.FrodoKEM640AES(), pqc.Category1, 128},
		{frodo.FrodoKEM640SHAKE(), pqc.Category1, 128},
		{frodo.FrodoKEM976AES(), pqc.Category3, 192},
		{frodo.FrodoKEM976SHAKE(), pqc.Category3, 192},
		{frodo.FrodoKEM1344AES(), pqc.Category5, 256},
		{frodo.FrodoKEM1344SHAKE(), pqc.Category5, 256},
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
			Assumptions:   pqc.AssumptionUnstructuredLattice,
			Attrs:         pqc.AttrHonBindKCT | pqc.AttrHonBindKPK | pqc.AttrMalBindKCT,
		}
		if got := kem.Security(); got != want {
			t.Fatalf("%s Security = %+v, want %+v", kem.Name(), got, want)
		}
	}
	if (frodo.Parameters{}).Security() != (pqc.Security{}) {
		t.Fatal("zero Parameters returned non-zero Security")
	}
}

func TestKEMInterface(t *testing.T) {
	var kem pqc.KEM = frodo.FrodoKEM640SHAKE()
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
