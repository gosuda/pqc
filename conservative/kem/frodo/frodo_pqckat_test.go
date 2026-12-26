//go:build pqckat

package frodo_test

import (
	"crypto"
	"testing"

	"gosuda.org/pqc/conservative/internal/kemtest"
	"gosuda.org/pqc/conservative/kem/frodo"
)

func TestFrodoMetaDigest(t *testing.T) {
	p := frodo.FrodoKEM640SHAKE()
	got, err := kemtest.ComputeKEMTestVectorsSHA256(p.String(), func(seed []byte) (crypto.Decapsulator, error) {
		return frodo.NewPrivateKey(p, seed)
	}, p.SeedSize(), p.EncapsSeedSize())
	if err != nil {
		t.Fatalf("ComputeKEMTestVectorsSHA256: %v", err)
	}
	if err := kemtest.VerifyMetaDigest("META.yml", got); err != nil {
		t.Fatal(err)
	}
}
