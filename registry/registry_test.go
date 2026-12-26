package registry_test

import (
	"errors"
	"fmt"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/registry"
	"gosuda.org/pqc/sealbox"
	"gosuda.org/pqc/secretbox"
	"gosuda.org/pqc/x509key"
)

func ExampleNewTier1() {
	reg := registry.NewTier1()
	s, ok := reg.LookupSealBox(pqc.SuiteSealBoxXWingAEGIS256)
	fmt.Println(ok, s.Name())
	// Output:
	// true SealBox-XWing-SHAKE256-AEGIS256-CMT
}

func TestRegistryLookupDuplicateAndIsolation(t *testing.T) {
	reg := registry.NewTier1()
	verifyTier1Lookups(t, reg)

	if err := reg.Add(registry.FromSealBox(sealbox.SuiteXWingAEGIS256())); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("duplicate Add err = %v, want ErrInvalidInput", err)
	}
	if len(registry.New().List()) != 0 {
		t.Fatalf("empty registry should have 0 entries")
	}
	if _, ok := reg.Lookup(pqc.SuiteSealBoxSNTRUP761HQC192Draft2025); ok {
		t.Fatalf("Tier 2 suite unexpectedly present in Tier 1 registry")
	}
}

func TestRegistryZeroValueAndIntegrityGuards(t *testing.T) {
	var zeroReg registry.Registry
	if err := zeroReg.Add(registry.FromSealBox(sealbox.SuiteXWingAEGIS256())); err != nil {
		t.Fatalf("zero-value Registry.Add failed: %v", err)
	}
	if _, ok := zeroReg.LookupSealBox(pqc.SuiteSealBoxXWingAEGIS256); !ok {
		t.Fatalf("entry missing after zero-value Registry.Add")
	}

	reg := registry.New()
	tampered := registry.FromSealBox(sealbox.SuiteXWingAEGIS256())
	tampered.SuiteID = pqc.SuiteSealBoxMLKEM1024P384AES
	if err := reg.Add(tampered); !errors.Is(err, pqc.ErrSuiteMismatch) {
		t.Fatalf("SuiteID downgrade Add err = %v, want ErrSuiteMismatch", err)
	}
	if err := reg.Add(registry.Entry{SuiteID: 0x9999, Name: "phantom"}); !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("phantom SuiteID Add err = %v, want ErrUnsupportedSuite", err)
	}
	if err := reg.Add(registry.Entry{SuiteID: pqc.SuiteSealBoxXWingAEGIS256, Name: "unbound"}); !errors.Is(err, pqc.ErrSuiteMismatch) {
		t.Fatalf("unbound SuiteID Add err = %v, want ErrSuiteMismatch", err)
	}
	verifyRegistryMutationGuards(t, reg)
}

func verifyRegistryMutationGuards(t *testing.T, reg *registry.Registry) {
	t.Helper()
	// Mutated FromSealBox cleared to SuiteID=0 must be rejected.
	zeroID := registry.FromSealBox(sealbox.SuiteXWingAEGIS256())
	zeroID.SuiteID = 0
	zeroID.OID = x509key.OIDMLDSA44()
	if err := reg.Add(zeroID); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("SuiteID=0 with bound SealBox err = %v, want ErrInvalidInput", err)
	}
	// OID-only entry mutated to populate exported SealBox or Kind must be rejected.
	pollutedOID := registry.FromOID("ML-DSA-44", x509key.OIDMLDSA44())
	pollutedOID.SealBox = sealbox.SuiteXWingAEGIS256()
	if err := reg.Add(pollutedOID); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("FromOID with exported SealBox err = %v, want ErrInvalidInput", err)
	}
	pollutedKind := registry.FromOID("ML-DSA-44", x509key.OIDMLDSA44())
	pollutedKind.Kind = pqc.KindSealBox
	if err := reg.Add(pollutedKind); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("FromOID with non-zero Kind err = %v, want ErrInvalidInput", err)
	}
	// SuiteID != 0 entry polluted with a second exported suite must be rejected.
	multiSuite := registry.FromSealBox(sealbox.SuiteXWingAEGIS256())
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
	if _, ok := reg.LookupSealBox(pqc.SuiteSealBoxMLKEM1024P384AES); !ok {
		t.Fatalf("missing SealBox MLKEM1024P384 suite")
	}
	if _, ok := reg.LookupAuthBox(pqc.SuiteAuthBoxMLDSA65Ed25519XWing); !ok {
		t.Fatalf("missing AuthBox MLDSA65Ed25519XWing suite")
	}
	if _, ok := reg.LookupAuthBoxPSK(pqc.SuiteAuthBoxPSKXWingAEGIS256); !ok {
		t.Fatalf("missing AuthBoxPSK XWing suite")
	}
	if e, ok := reg.LookupOID(x509key.OIDMLDSA65()); !ok || e.Name != "ML-DSA-65" {
		t.Fatalf("LookupOID ML-DSA-65 = (%+v, %v)", e, ok)
	}
	if e, ok := reg.LookupOID(x509key.OIDMLDSA87Ed448()); !ok || e.Name != "ML-DSA-87+Ed448" {
		t.Fatalf("LookupOID ML-DSA-87+Ed448 (.51) = (%+v, %v)", e, ok)
	}
}
