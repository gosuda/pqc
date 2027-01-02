//go:build pqckat

package openssh_test

import (
	"crypto"
	"testing"

	"gosuda.org/pqc/internal/kemtest"
	"gosuda.org/pqc/kem/hybrid/openssh"
)

func TestOpenSSHMetaDigest(t *testing.T) {
	got, err := kemtest.ComputeKEMTestVectorsSHA256("sntrup761x25519-sha512", func(seed []byte) (crypto.Decapsulator, error) {
		sk, err := openssh.ImportSeed(seed)
		if err != nil {
			return nil, err
		}
		return sk.AsDecapsulator(), nil
	}, openssh.SeedSize, openssh.EncapsSeedSize)
	if err != nil {
		t.Fatalf("ComputeKEMTestVectorsSHA256: %v", err)
	}
	if err := kemtest.VerifyMetaDigest("META.yml", got); err != nil {
		t.Fatal(err)
	}
}
