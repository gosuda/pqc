//go:build pqckat

package openssh_test

import (
	"crypto"
	"testing"

	"gosuda.org/pqc/conservative/internal/kemtest"
	"gosuda.org/pqc/conservative/kem/openssh"
)

func TestOpenSSHMetaDigest(t *testing.T) {
	got, err := kemtest.ComputeKEMTestVectorsSHA256("sntrup761x25519-sha512", func(seed []byte) (crypto.Decapsulator, error) {
		return openssh.NewPrivateKey(seed)
	}, openssh.SeedSize, openssh.EncapsSeedSize)
	if err != nil {
		t.Fatalf("ComputeKEMTestVectorsSHA256: %v", err)
	}
	if err := kemtest.VerifyMetaDigest("META.yml", got); err != nil {
		t.Fatal(err)
	}
}
