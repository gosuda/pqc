package hqc_test

import (
	"bytes"
	"errors"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/kem/hqc"
)

func TestSecurity(t *testing.T) {
	cases := []struct {
		p    hqc.Parameters
		cat  pqc.Category
		bits int
	}{
		{hqc.HQC1(), pqc.Category1, 128},
		{hqc.HQC3(), pqc.Category3, 192},
		{hqc.HQC5(), pqc.Category5, 256},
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
			Status:        pqc.StatusProvisional,
			Assumptions:   pqc.AssumptionCode,
			Attrs:         pqc.AttrHonBindKCT | pqc.AttrHonBindKPK,
		}
		if got := kem.Security(); got != want {
			t.Fatalf("%s Security = %+v, want %+v", kem.Name(), got, want)
		}
	}
	if (hqc.Parameters{}).Security() != (pqc.Security{}) {
		t.Fatal("zero Parameters returned non-zero Security")
	}
}

func TestKEMInterface(t *testing.T) {
	var kem pqc.KEM = hqc.HQC1()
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
