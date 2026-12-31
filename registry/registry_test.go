package registry_test

import (
	"errors"
	"fmt"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/cascade"
	"gosuda.org/pqc/registry"
	"gosuda.org/pqc/sealbox"
	"gosuda.org/pqc/secretbox"
)

func ExampleNewDefault() {
	reg := registry.NewDefault()
	s, ok := reg.LookupSealBox(pqc.SuiteSealBoxX448MLKEM1024AEGIS256)
	fmt.Println(ok, s.Name())
	// Output:
	// true SealBox-X448-MLKEM1024-AEGIS256-CMT
}

func TestRegistryLookupDuplicateAndIsolation(t *testing.T) {
	reg := registry.NewDefault()
	verifyDefaultLookups(t, reg)

	if err := reg.Add(registry.FromSealBox(sealbox.Default())); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("duplicate SealBox Add err = %v, want ErrInvalidInput", err)
	}
	if err := reg.Add(registry.FromCascade(cascade.Default())); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("duplicate Cascade Add err = %v, want ErrInvalidInput", err)
	}
	if len(registry.New().List()) != 0 {
		t.Fatalf("empty registry should have 0 entries")
	}
	if _, ok := reg.Lookup(pqc.SuiteSealBoxX448MLKEM1024HQC5); ok {
		t.Fatalf("non-baseline sealbox suite unexpectedly present in default registry")
	}
	if _, ok := reg.LookupCascade(pqc.SuiteCascadeDecaf448MLKEM1024HQC5AES256GCM); ok {
		t.Fatalf("non-baseline cascade suite unexpectedly present in default registry")
	}
}

func TestZeroValueAndNilSafety(t *testing.T) {
	var nilReg *registry.Registry
	if err := nilReg.Add(registry.FromSealBox(sealbox.Default())); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("nil Registry.Add = %v, want ErrInvalidInput", err)
	}
	if _, ok := nilReg.Lookup(pqc.SuiteSealBoxX448MLKEM1024AEGIS256); ok {
		t.Fatalf("nil Registry.Lookup should return false")
	}
	if _, ok := nilReg.LookupCascade(pqc.SuiteCascadeDecaf448MLKEM1024AEGIS256); ok {
		t.Fatalf("nil Registry.LookupCascade should return false")
	}

	var zeroReg registry.Registry
	if err := zeroReg.Add(registry.FromSealBox(sealbox.Default()), registry.FromCascade(cascade.Default())); err != nil {
		t.Fatalf("zero-value Registry.Add failed: %v", err)
	}
	if _, ok := zeroReg.LookupSealBox(pqc.SuiteSealBoxX448MLKEM1024AEGIS256); !ok {
		t.Fatalf("sealbox entry missing after zero-value Registry.Add")
	}
	if _, ok := zeroReg.LookupCascade(pqc.SuiteCascadeDecaf448MLKEM1024AEGIS256); !ok {
		t.Fatalf("cascade entry missing after zero-value Registry.Add")
	}

	verifyTamperedEntryRejections(t)
}

func verifyTamperedEntryRejections(t *testing.T) {
	t.Helper()
	reg := registry.New()
	tampered := registry.FromSealBox(sealbox.Default())
	tampered.SuiteID = pqc.SuiteSealBoxP521MLKEM1024XAES256GCM
	badFamily := registry.FromSealBox(sealbox.Default())
	badFamily.Family = pqc.FamilyAuthBox
	multiSuite := registry.FromSealBox(sealbox.Default())
	multiSuite.SecretBox = secretbox.Default()

	badCascadeID := registry.FromCascade(cascade.Default())
	badCascadeID.SuiteID = pqc.SuiteCascadeP521MLKEM1024AES256GCM
	badCascadeFamily := registry.FromCascade(cascade.Default())
	badCascadeFamily.Family = pqc.FamilySealBox
	multiCascade := registry.FromCascade(cascade.Default())
	multiCascade.SealBox = sealbox.Default()

	cases := []struct {
		name  string
		entry registry.Entry
		want  error
	}{
		{"downgrade", tampered, pqc.ErrSuiteMismatch},
		{"family-mismatch", badFamily, pqc.ErrSuiteMismatch},
		{"phantom", registry.Entry{SuiteID: 0x9999, Name: "phantom"}, pqc.ErrUnsupportedSuite},
		{"unbound", registry.Entry{SuiteID: pqc.SuiteSealBoxX448MLKEM1024AEGIS256, Name: "unbound", Family: pqc.FamilySealBox}, pqc.ErrSuiteMismatch},
		{"multi-suite", multiSuite, pqc.ErrSuiteMismatch},
		{"cascade-zero", registry.FromCascade(cascade.Suite{}), pqc.ErrInvalidInput},
		{"cascade-downgrade", badCascadeID, pqc.ErrSuiteMismatch},
		{"cascade-family-mismatch", badCascadeFamily, pqc.ErrSuiteMismatch},
		{"cascade-unbound", registry.Entry{SuiteID: pqc.SuiteCascadeDecaf448MLKEM1024AEGIS256, Name: "unbound-cascade", Family: pqc.FamilyCascade}, pqc.ErrSuiteMismatch},
		{"cascade-multi-suite", multiCascade, pqc.ErrSuiteMismatch},
	}
	for _, tc := range cases {
		if err := reg.Add(tc.entry); !errors.Is(err, tc.want) {
			t.Fatalf("%s Add err = %v, want %v", tc.name, err, tc.want)
		}
	}
}

func verifyDefaultLookups(t *testing.T, reg *registry.Registry) {
	t.Helper()
	verifyDefaultSecretAndCascadeLookups(t, reg)
	verifyDefaultSealAndAuthLookups(t, reg)
	if got := len(reg.List()); got != 9 {
		t.Fatalf("NewDefault().List() count = %d, want 9", got)
	}
}

func verifyDefaultSecretAndCascadeLookups(t *testing.T, reg *registry.Registry) {
	t.Helper()
	for _, id := range []pqc.SuiteID{
		pqc.SuiteSecretBoxAEGIS256CMT,
		pqc.SuiteSecretBoxXAES256GCMCTX,
		pqc.SuiteSecretBoxXChaCha20CTX,
	} {
		if _, ok := reg.LookupSecretBox(id); !ok {
			t.Fatalf("missing SecretBox suite %#04x", uint16(id))
		}
	}
	for _, id := range []pqc.SuiteID{
		pqc.SuiteCascadeP521MLKEM1024AES256GCM,
		pqc.SuiteCascadeDecaf448MLKEM1024AEGIS256,
	} {
		if _, ok := reg.LookupCascade(id); !ok {
			t.Fatalf("missing Cascade suite %#04x", uint16(id))
		}
	}
}

func verifyDefaultSealAndAuthLookups(t *testing.T, reg *registry.Registry) {
	t.Helper()
	for _, id := range []pqc.SuiteID{
		pqc.SuiteSealBoxX448MLKEM1024AEGIS256,
		pqc.SuiteSealBoxP521MLKEM1024XAES256GCM,
	} {
		if _, ok := reg.LookupSealBox(id); !ok {
			t.Fatalf("missing SealBox suite %#04x", uint16(id))
		}
	}
	for _, id := range []pqc.SuiteID{
		pqc.SuiteAuthBoxMLDSA87Ed448X448MLKEM1024,
		pqc.SuiteAuthBoxMLDSA87P521MLKEM1024,
	} {
		if _, ok := reg.LookupAuthBox(id); !ok {
			t.Fatalf("missing AuthBox suite %#04x", uint16(id))
		}
	}
}
