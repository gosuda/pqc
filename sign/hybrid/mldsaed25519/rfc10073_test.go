package mldsaed25519_test

import (
	"bytes"
	"encoding/json"
	"errors"
	"os"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/sign/hybrid/mldsaed25519"
	"gosuda.org/pqc/sign/mldsa"
)

// RFC 10073 Appendix E, id-MLDSA65-Ed25519-SHA512, with both contexts.
func TestRFC10073Ed25519(t *testing.T) {
	raw, err := os.ReadFile("testdata/rfc10073.json")
	if err != nil {
		t.Fatal(err)
	}
	var tc struct{ PK, SK, S, SWithContext []byte }
	if err := json.Unmarshal(raw, &tc); err != nil || len(tc.SK) != 64 {
		t.Fatalf("invalid RFC 10073 fixture: %v", err)
	}
	sk, err := mldsaed25519.ImportComponentSeeds(tc.SK[:mldsa.SeedSize], tc.SK[mldsa.SeedSize:])
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	checkComponentExport(t, sk, tc.PK, tc.SK)
	pk, err := mldsaed25519.ImportPublicKey(tc.PK)
	if err != nil {
		t.Fatal(err)
	}
	msg := []byte("The quick brown fox jumps over the lazy dog.")
	const ctx = "The lethargic, colorless dog sat beneath the energetic, stationary fox."
	for _, vector := range []struct {
		context string
		sig     []byte
	}{{"", tc.S}, {ctx, tc.SWithContext}} {
		if err := pk.VerifyContext(msg, vector.sig, vector.context); err != nil {
			t.Fatalf("RFC 10073 context %q: %v", vector.context, err)
		}
	}
}

func checkComponentExport(t *testing.T, sk *mldsaed25519.PrivateKey, wantPK, wantSeed []byte) {
	t.Helper()
	if pkRaw, err := sk.PublicKey().ExportRaw(); err != nil || !bytes.Equal(pkRaw, wantPK) {
		t.Fatalf("RFC 10073 public key mismatch: %v", err)
	}
	if seed, err := sk.ExportSeed(); seed != nil || !errors.Is(err, pqc.ErrNoSeed) {
		t.Fatalf("ExportSeed = %d bytes, %v; want no seed and ErrNoSeed", len(seed), err)
	}
	checkMasterSeedSupport(t, sk)
	pqSeed, edSeed, err := sk.ExportComponentSeeds()
	if err != nil || !bytes.Equal(pqSeed, wantSeed[:mldsa.SeedSize]) || !bytes.Equal(edSeed, wantSeed[mldsa.SeedSize:]) {
		t.Fatalf("RFC 10073 component seed mismatch: %v", err)
	}
}

func checkMasterSeedSupport(t *testing.T, sk *mldsaed25519.PrivateKey) {
	t.Helper()
	if support := sk.Support(pqc.OpExportSeed); support.Allowed || !errors.Is(support.Reason, pqc.ErrNoSeed) {
		t.Fatalf("Support(OpExportSeed) = %+v; want ErrNoSeed", support)
	}
}
