package openssh_test

import (
	"bytes"
	"errors"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/kem/hybrid/openssh"
)

func TestKEMInterfaceAndSecurity(t *testing.T) {
	kem := openssh.KEM()
	want := pqc.Security{
		Category:      pqc.Category1,
		IND:           pqc.INDCCA2,
		Reject:        pqc.RejectMixed,
		ClassicalBits: 128,
		ConstantTime:  true,
		FIPS:          pqc.FIPSNone,
		Status:        pqc.StatusFinal,
		Assumptions:   pqc.AssumptionECC | pqc.AssumptionStructuredLattice,
		Attrs:         pqc.AttrHonBindKCT | pqc.AttrHonBindKPK,
	}
	if got := openssh.Security(); got != want || kem.Security() != want {
		t.Fatalf("Security = %+v / %+v, want %+v", got, kem.Security(), want)
	}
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
