package sntrup_test

import (
	"bytes"
	"errors"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/kem/sntrup"
)

func TestSecurity(t *testing.T) {
	cases := []struct {
		p    sntrup.Parameters
		cat  pqc.Category
		bits int
	}{
		{sntrup.SNTRUP761(), pqc.Category1, 128},
		{sntrup.SNTRUP1013(), pqc.Category3, 192},
		{sntrup.SNTRUP1277(), pqc.Category5, 256},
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
			Assumptions:   pqc.AssumptionStructuredLattice,
			Attrs:         pqc.AttrZeroDFR | pqc.AttrHonBindKCT | pqc.AttrHonBindKPK | pqc.AttrMalBindKCT,
		}
		if got := kem.Security(); got != want {
			t.Fatalf("%s Security = %+v, want %+v", kem.Name(), got, want)
		}
	}
	if (sntrup.Parameters{}).Security() != (pqc.Security{}) {
		t.Fatal("zero Parameters returned non-zero Security")
	}
}

func TestKEMInterface(t *testing.T) {
	var kem pqc.KEM = sntrup.SNTRUP761()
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
