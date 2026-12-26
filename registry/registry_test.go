package registry_test

import (
	"errors"
	"fmt"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/registry"
	"gosuda.org/pqc/sealbox"
	"gosuda.org/pqc/secretbox"
)

func ExampleNewTier1() {
	reg := registry.NewTier1()
	s, ok := reg.LookupSealBox(pqc.SuiteSealBoxX448MLKEM1024AEGIS256)
	fmt.Println(ok, s.Name())
	// Output:
	// true SealBox-X448-MLKEM1024-AEGIS256-CMT
}

func TestRegistryLookupDuplicateAndIsolation(t *testing.T) {
	reg := registry.NewTier1()
	verifyTier1Lookups(t, reg)

	if err := reg.Add(registry.FromSealBox(sealbox.SuiteX448MLKEM1024AEGIS256())); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("duplicate Add err = %v, want ErrInvalidInput", err)
	}
	if len(registry.New().List()) != 0 {
		t.Fatalf("empty registry should have 0 entries")
	}
	if _, ok := reg.Lookup(pqc.SuiteSealBoxX448MLKEM1024HQC5); ok {
		t.Fatalf("Tier 2 suite unexpectedly present in Tier 1 registry")
	}
}

func TestZeroValueAndNilSafety(t *testing.T) {
	var nilReg *registry.Registry
	if err := nilReg.Add(registry.FromSealBox(sealbox.SuiteX448MLKEM1024AEGIS256())); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("nil Registry.Add = %v, want ErrInvalidInput", err)
	}
	if _, ok := nilReg.Lookup(pqc.SuiteSealBoxX448MLKEM1024AEGIS256); ok {
		t.Fatalf("nil Registry.Lookup should return false")
	}

	var zeroReg registry.Registry
	if err := zeroReg.Add(registry.FromSealBox(sealbox.SuiteX448MLKEM1024AEGIS256())); err != nil {
		t.Fatalf("zero-value Registry.Add failed: %v", err)
	}
	if _, ok := zeroReg.LookupSealBox(pqc.SuiteSealBoxX448MLKEM1024AEGIS256); !ok {
		t.Fatalf("entry missing after zero-value Registry.Add")
	}

	reg := registry.New()
	tampered := registry.FromSealBox(sealbox.SuiteX448MLKEM1024AEGIS256())
	tampered.SuiteID = pqc.SuiteSealBoxP384MLKEM1024AES256GCM
	if err := reg.Add(tampered); !errors.Is(err, pqc.ErrSuiteMismatch) {
		t.Fatalf("SuiteID downgrade Add err = %v, want ErrSuiteMismatch", err)
	}
	if err := reg.Add(registry.Entry{SuiteID: 0x9999, Name: "phantom"}); !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("phantom SuiteID Add err = %v, want ErrUnsupportedSuite", err)
	}
	if err := reg.Add(registry.Entry{SuiteID: pqc.SuiteSealBoxX448MLKEM1024AEGIS256, Name: "unbound"}); !errors.Is(err, pqc.ErrSuiteMismatch) {
		t.Fatalf("unbound SuiteID Add err = %v, want ErrSuiteMismatch", err)
	}
	multiSuite := registry.FromSealBox(sealbox.SuiteX448MLKEM1024AEGIS256())
	multiSuite.SecretBox = secretbox.SuiteAEGIS256CMT()
	if err := reg.Add(multiSuite); !errors.Is(err, pqc.ErrSuiteMismatch) {
		t.Fatalf("multi-suite Entry err = %v, want ErrSuiteMismatch", err)
	}
}

func verifyTier1Lookups(t *testing.T, reg *registry.Registry) {
	t.Helper()
	if _, ok := reg.LookupSecretBox(pqc.SuiteSecretBoxAEGIS256CMT); !ok {
		t.Fatalf("missing SecretBox AEGIS256 suite")
	}
	if _, ok := reg.LookupSealBox(pqc.SuiteSealBoxP384MLKEM1024AES256GCM); !ok {
		t.Fatalf("missing SealBox P384MLKEM1024 suite")
	}
	if _, ok := reg.LookupAuthBox(pqc.SuiteAuthBoxMLDSA87Ed448X448MLKEM1024); !ok {
		t.Fatalf("missing AuthBox MLDSA87Ed448X448MLKEM1024 suite")
	}
	if _, ok := reg.LookupAuthBoxPSK(pqc.SuiteAuthBoxPSKX448MLKEM1024AEGIS256); !ok {
		t.Fatalf("missing AuthBoxPSK X448MLKEM1024 suite")
	}
	if got := len(reg.List()); got != 13 {
		t.Fatalf("NewTier1().List() count = %d, want 13", got)
	}
}
