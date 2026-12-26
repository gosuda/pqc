package kemtest_test

import (
	"crypto"
	stdmlkem "crypto/mlkem"
	"testing"

	"gosuda.org/pqc/kem/kemtest"
)

func TestStdlibMLKEM768DigestDeterministic(t *testing.T) {
	keygen := func(seed []byte) (crypto.Decapsulator, error) {
		return stdmlkem.NewDecapsulationKey768(seed)
	}
	d1, err := kemtest.ComputeKEMTestVectorsSHA256("ML-KEM-768", keygen, stdmlkem.SeedSize, 32)
	if err != nil {
		t.Fatalf("ComputeKEMTestVectorsSHA256 #1: %v", err)
	}
	d2, err := kemtest.ComputeKEMTestVectorsSHA256("ML-KEM-768", keygen, stdmlkem.SeedSize, 32)
	if err != nil {
		t.Fatalf("ComputeKEMTestVectorsSHA256 #2: %v", err)
	}
	if d1 != d2 {
		t.Fatalf("non-deterministic digest: %x != %x", d1, d2)
	}
}
