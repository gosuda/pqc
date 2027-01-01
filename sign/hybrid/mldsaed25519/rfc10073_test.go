package mldsaed25519_test

import (
	"bytes"
	"encoding/json"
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
	sk, err := mldsaed25519.NewPrivateKeyFromComponentSeeds(tc.SK[:mldsa.SeedSize], tc.SK[mldsa.SeedSize:])
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	pk, err := mldsaed25519.NewPublicKey(tc.PK)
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
		if err := mldsaed25519.Verify(pk, msg, vector.sig, opts); err != nil {
			t.Fatalf("RFC 10073 context %q: %v", vector.context, err)
		}
	}
}
