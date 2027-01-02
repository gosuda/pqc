//go:build pqckat

package sntrup_test

import (
	"crypto"
	"testing"

	"gosuda.org/pqc/internal/kemtest"
	"gosuda.org/pqc/kem/sntrup"
)

func TestSNTRUPMetaDigest(t *testing.T) {
	got, err := kemtest.ComputeKEMTestVectorsSHA256("sntrup761", func(seed []byte) (crypto.Decapsulator, error) {
		sk, err := sntrup.SNTRUP761().ImportSeed(seed)
		if err != nil {
			return nil, err
		}
		return sk.AsDecapsulator(), nil
	}, sntrup.SeedSize, sntrup.EncapsSeedSize)
	if err != nil {
		t.Fatalf("ComputeKEMTestVectorsSHA256: %v", err)
	}
	if err := kemtest.VerifyMetaDigest("META.yml", got); err != nil {
		t.Fatal(err)
	}
}
