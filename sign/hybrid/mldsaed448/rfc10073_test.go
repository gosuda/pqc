package mldsaed448_test

import (
	"bytes"
	"encoding/json"
	"os"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/sign/hybrid/mldsaed448"
	"gosuda.org/pqc/sign/mldsa"
)

// RFC 10073 Appendix E, id-MLDSA87-Ed448-SHAKE256, with both contexts.
func TestRFC10073Ed448(t *testing.T) {
	raw, err := os.ReadFile("testdata/rfc10073.json")
	if err != nil {
		t.Fatal(err)
	}
	var tc struct{ PK, SK, S, SWithContext []byte }
	if err := json.Unmarshal(raw, &tc); err != nil || len(tc.SK) != 89 {
		t.Fatalf("invalid RFC 10073 fixture: %v", err)
	}
	sk, err := mldsaed448.NewPrivateKeyFromComponentSeeds(tc.SK[:mldsa.SeedSize], tc.SK[mldsa.SeedSize:])
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	pk, err := mldsaed448.NewPublicKey(tc.PK)
	if err != nil || !bytes.Equal(sk.PublicKey().Bytes(), tc.PK) {
		t.Fatalf("RFC 10073 public key mismatch: %v", err)
	}
	msg := []byte("The quick brown fox jumps over the lazy dog.")
	const ctx = "The lethargic, colorless dog sat beneath the energetic, stationary fox."
	for _, vector := range []struct {
		context string
		sig     []byte
	}{{"", tc.S}, {ctx, tc.SWithContext}} {
		opts := &pqc.SignOptions{Context: vector.context}
		if err := mldsaed448.Verify(pk, msg, vector.sig, opts); err != nil {
			t.Fatalf("RFC 10073 context %q: %v", vector.context, err)
		}
	}
}
