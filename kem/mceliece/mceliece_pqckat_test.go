//go:build pqckat

package mceliece_test

import (
	"crypto"
	"testing"

	"gosuda.org/pqc/internal/kemtest"
	"gosuda.org/pqc/kem/mceliece"
)

func TestMcElieceMetaDigest(t *testing.T) {
	p := mceliece.McEliece348864f()
	ws, err := mceliece.NewWorkspace(p)
	if err != nil {
		t.Fatal(err)
	}
	defer ws.Destroy()
	spec := kemtest.KEMVectorSpec{
		Scheme:        p.String(),
		Rounds:        kemtest.TestVectorIterations,
		KeySeedLen:    mceliece.SeedSize,
		EncapsSeedLen: mceliece.EncapsSeedSize,
	}
	keygen := func(seed []byte) (crypto.Decapsulator, error) {
		sk, err := mceliece.NewPrivateKeyWithWorkspace(ws, seed)
		if err != nil {
			return nil, err
		}
		return sk.AsDecapsulator(), nil
	}
	if testing.Short() {
		spec.Rounds = 2
		got, err := kemtest.ComputeKEMTestVectorsSHA256N(spec, keygen)
		if err != nil || got == ([32]byte{}) {
			t.Fatalf("short sanity failed: %v", err)
		}
		return
	}
	got, err := kemtest.ComputeKEMTestVectorsSHA256N(spec, keygen)
	if err != nil {
		t.Fatalf("ComputeKEMTestVectorsSHA256N: %v", err)
	}
	if err := kemtest.VerifyMetaDigest("META.yml", got); err != nil {
		t.Fatal(err)
	}
}
