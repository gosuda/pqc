//go:build pqckat

package sntrup_test

import (
	"crypto"
	"testing"

	"gosuda.org/pqc/conservative/internal/kemtest"
	"gosuda.org/pqc/conservative/kem/sntrup"
)

func TestSNTRUPMetaDigest(t *testing.T) {
	got, err := kemtest.ComputeKEMTestVectorsSHA256("sntrup761", func(seed []byte) (crypto.Decapsulator, error) {
		return sntrup.NewPrivateKey(sntrup.SNTRUP761(), seed)
	}, sntrup.SeedSize, sntrup.EncapsSeedSize)
	if err != nil {
		t.Fatalf("ComputeKEMTestVectorsSHA256: %v", err)
	}
	if err := kemtest.VerifyMetaDigest("META.yml", got); err != nil {
		t.Fatal(err)
	}
}
