package sntrup_test

import (
	"bytes"
	"encoding/json"
	"os"
	"testing"

	"gosuda.org/pqc/kem/sntrup"
)

type roundThreeVector struct{ PK, SK, CT, SS []byte }

func roundThreeVectors(t *testing.T, p sntrup.Parameters) []roundThreeVector {
	t.Helper()
	raw, err := os.ReadFile("testdata/" + p.Name() + ".json")
	if err != nil {
		t.Fatal(err)
	}
	var cases []roundThreeVector
	if err := json.Unmarshal(raw, &cases); err != nil || len(cases) != 2 {
		t.Fatalf("expected two KATs, got %d: %v", len(cases), err)
	}
	return cases
}

// Counts 0 and 1 from KAT/kem/<name>/kat_kem.rsp in the NTRU Prime
// round-three submission (20201007). The submission uses a different RNG,
// so start from the published expanded keys rather than its DRBG seed.
func TestSNTRUPRoundThreeVectors(t *testing.T) {
	for _, p := range []sntrup.Parameters{sntrup.SNTRUP761(), sntrup.SNTRUP1013(), sntrup.SNTRUP1277()} {
		t.Run(p.Name(), func(t *testing.T) {
			for i, tc := range roundThreeVectors(t, p) {
				sk, err := sntrup.NewPrivateKeyFromExpanded(p, tc.SK)
				if err != nil {
					t.Fatalf("case %d: %v", i, err)
				}
				t.Cleanup(sk.Destroy)
				pk, err := sntrup.NewPublicKey(p, tc.PK)
				if err != nil || !pk.Equal(sk.PublicKey()) {
					t.Fatalf("case %d: public key mismatch: %v", i, err)
				}
				ss, err := sk.Decapsulate(tc.CT)
				if err != nil || !bytes.Equal(ss, tc.SS) {
					t.Fatalf("case %d: decapsulation mismatch: %v", i, err)
				}
			}
		})
	}
}
