package mldsaed448_test

import (
	"testing"

	"gosuda.org/pqc/sign/hybrid/mldsaed448"
)

var reusedSeed [mldsaed448.SeedSize]byte

func TestZeroAllocSeedExport(t *testing.T) {
	sk, err := mldsaed448.GenerateKey()
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	defer clear(reusedSeed[:])
	if allocs := testing.AllocsPerRun(20, func() {
		seed, err := sk.ExportSeed()
		if err != nil {
			t.Fatal(err)
		}
		copy(reusedSeed[:], seed)
		clear(seed)
	}); allocs != 0 {
		t.Fatalf("ExportSeed with caller buffer: %v allocs, want 0", allocs)
	}
}

func BenchmarkMLDSAEd448(b *testing.B) {
	msg := []byte("composite mldsa87-ed448 benchmark")
	sk, err := mldsaed448.GenerateKey()
	if err != nil {
		b.Fatal(err)
	}
	defer sk.Destroy()
	pk := sk.PublicKey()
	sig, err := sk.SignDeterministic(msg)
	if err != nil {
		b.Fatal(err)
	}

	b.Run("KeyGen", func(b *testing.B) {
		b.ReportAllocs()
		for b.Loop() {
			k, err := mldsaed448.GenerateKey()
			if err != nil {
				b.Fatal(err)
			}
			k.Destroy()
		}
	})
	b.Run("SignDeterministic", func(b *testing.B) {
		b.ReportAllocs()
		for b.Loop() {
			if _, err := sk.SignDeterministic(msg); err != nil {
				b.Fatal(err)
			}
		}
	})
	b.Run("Verify", func(b *testing.B) {
		b.ReportAllocs()
		for b.Loop() {
			if err := pk.Verify(msg, sig); err != nil {
				b.Fatal(err)
			}
		}
	})
}
