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

func ExampleNewBuilder() {
	b := registry.NewBuilder()
	if err := b.AddBaseline(); err != nil {
		panic(err)
	}
	reg := b.Build()
	s, ok := reg.LookupSealBox(pqc.SuiteSealBoxX448MLKEM1024AEGIS256)
	fmt.Println(ok, s.Name())
	// Output:
	// true SealBox-X448-MLKEM1024-AEGIS256-CMT
}

func TestRegistryLookupDuplicateAndIsolation(t *testing.T) {
	b := registry.NewBuilder()
	if err := b.AddBaseline(); err != nil {
		t.Fatal(err)
	}
	reg := b.Build()
	verifyDefaultLookups(t, reg)

	if err := b.Add(registry.FromSealBox(sealbox.Default())); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("duplicate SealBox Add err = %v, want ErrInvalidInput", err)
	}
	if err := b.Add(registry.FromCascade(cascade.Default())); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("duplicate Cascade Add err = %v, want ErrInvalidInput", err)
	}
	if len(registry.NewBuilder().Build().List()) != 0 {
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
	var builder *registry.Builder
	nilReg := builder.Build()
	if err := builder.Add(registry.FromSealBox(sealbox.Default())); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("nil Builder.Add = %v, want ErrInvalidInput", err)
	}
	if _, ok := nilReg.Lookup(pqc.SuiteSealBoxX448MLKEM1024AEGIS256); ok {
		t.Fatalf("nil Registry.Lookup should return false")
	}
	if _, ok := nilReg.LookupCascade(pqc.SuiteCascadeDecaf448MLKEM1024AEGIS256); ok {
		t.Fatalf("nil Registry.LookupCascade should return false")
	}

	var zero registry.Builder
	if err := zero.Add(registry.FromSealBox(sealbox.Default()), registry.FromCascade(cascade.Default())); err != nil {
		t.Fatalf("zero-value Builder.Add failed: %v", err)
	}
	zeroReg := zero.Build()
	if _, ok := zeroReg.LookupSealBox(pqc.SuiteSealBoxX448MLKEM1024AEGIS256); !ok {
		t.Fatalf("sealbox entry missing after zero-value Builder.Add")
	}
	if _, ok := zeroReg.LookupCascade(pqc.SuiteCascadeDecaf448MLKEM1024AEGIS256); !ok {
		t.Fatalf("cascade entry missing after zero-value Builder.Add")
	}

	verifyTamperedEntryRejections(t)
}

func verifyTamperedEntryRejections(t *testing.T) {
	t.Helper()
	b := registry.NewBuilder()
	tampered := registry.FromSealBox(sealbox.Default())
	tampered.SuiteID = pqc.SuiteSealBoxP521MLKEM1024XAES256GCM
	badFamily := registry.FromSealBox(sealbox.Default())
	badFamily.Family = pqc.FamilyAuthBox
	badName := registry.FromSealBox(sealbox.Default())
	badName.Name = sealbox.NIST().Name()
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
		{"inconsistent-name", badName, pqc.ErrSuiteMismatch},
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
		if err := b.Add(tc.entry); !errors.Is(err, tc.want) {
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

func TestLookupWithoutAllocation(t *testing.T) {
	b := registry.NewBuilder()
	if err := b.AddBaseline(); err != nil {
		t.Fatal(err)
	}
	reg := b.Build()
	id := cascade.Default().ID()
	if n := testing.AllocsPerRun(100, func() {
		if s, ok := reg.LookupCascade(id); !ok || s.ID() != id {
			t.Fatal("registry changed during lookup")
		}
	}); n != 0 {
		t.Fatalf("LookupCascade allocated %g times", n)
	}
}

func TestSnapshotIsolation(t *testing.T) {
	b := registry.NewBuilder()
	first := registry.FromCascade(cascade.Default())
	second := registry.FromSealBox(sealbox.Default())
	if err := b.Add(first); err != nil {
		t.Fatal(err)
	}
	before := b.Build()
	if err := b.Add(second, first); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatal(err)
	}
	if _, ok := b.Build().Lookup(second.SuiteID); ok {
		t.Fatal("partial batch registered")
	}
	if err := b.Add(second); err != nil {
		t.Fatal(err)
	}
	if _, ok := before.Lookup(second.SuiteID); ok {
		t.Fatal("snapshot followed builder")
	}
	checkPublishedList(t, b.Build(), first)
}

func checkPublishedList(t *testing.T, after *registry.Registry, first registry.Entry) {
	t.Helper()
	entries := after.List()
	if len(entries) != 2 || entries[0].SuiteID >= entries[1].SuiteID {
		t.Fatal("snapshot order")
	}
	clear(entries)
	if got, ok := after.Lookup(first.SuiteID); !ok || got.Name != first.Name {
		t.Fatal("List shares storage with registry")
	}
}
