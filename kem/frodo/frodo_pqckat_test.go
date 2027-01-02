//go:build pqckat

package frodo_test

import (
	"bytes"
	"crypto"
	"testing"

	"gosuda.org/pqc/internal/kemtest"
	"gosuda.org/pqc/kem/frodo"
)

const frodoExpandedKAT = true

func frodoOfficialCiphertext(t *testing.T, pk *frodo.PublicKey, rng *nistKATDRBG, v frodoOfficialVector) []byte {
	t.Helper()
	seed := make([]byte, pk.Parameters().EncapsSeedSize())
	rng.generate(seed)
	ss, ct, err := pk.EncapsulateWithSeedForKAT(seed)
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(ss, v.SS) {
		t.Fatalf("encapsulated shared secret = %x, want %x", ss, v.SS)
	}
	return ct
}

func TestFrodoMetaDigest(t *testing.T) {
	p := frodo.FrodoKEM640SHAKE()
	got, err := kemtest.ComputeKEMTestVectorsSHA256(p.String(), func(seed []byte) (crypto.Decapsulator, error) {
		sk, err := p.ImportSeed(seed)
		if err != nil {
			return nil, err
		}
		return sk.AsDecapsulator(), nil
	}, p.SeedSize(), p.EncapsSeedSize())
	if err != nil {
		t.Fatalf("ComputeKEMTestVectorsSHA256: %v", err)
	}
	if err := kemtest.VerifyMetaDigest("META.yml", got); err != nil {
		t.Fatal(err)
	}
}
