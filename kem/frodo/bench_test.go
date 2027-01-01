package frodo_test

import (
	"testing"

	"gosuda.org/pqc/kem/frodo"
)

func BenchmarkFrodo640SHAKE(b *testing.B) {
	params := frodo.FrodoKEM640SHAKE()
	b.Run("KeyGen", func(b *testing.B) {
		b.ReportAllocs()
		for b.Loop() {
			sk, err := frodo.GenerateKey(params)
			if err != nil {
				b.Fatal(err)
			}
			sk.Destroy()
		}
	})
	sk, _ := frodo.GenerateKey(params)
	defer sk.Destroy()
	pk := sk.PublicKey()
	ss := make([]byte, params.SharedKeySize())
	ct := make([]byte, params.CiphertextSize())
	b.Run("EncapsulateTo", func(b *testing.B) {
		b.ReportAllocs()
		for b.Loop() {
			if err := pk.EncapsulateTo(ss, ct); err != nil {
				b.Fatal(err)
			}
		}
	})
	_ = pk.EncapsulateTo(ss, ct)
	b.Run("DecapsulateTo", func(b *testing.B) {
		b.ReportAllocs()
		for b.Loop() {
			if err := sk.DecapsulateTo(ss, ct); err != nil {
				b.Fatal(err)
			}
		}
	})
}

func TestZeroAllocHotPath(t *testing.T) {
	if raceEnabled {
		t.Skip("race detector instrumentation adds heap allocations")
	}
	params := frodo.FrodoKEM640SHAKE()
	sk, err := frodo.GenerateKey(params)
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	pk := sk.PublicKey()
	ss := make([]byte, params.SharedKeySize())
	ct := make([]byte, params.CiphertextSize())
	if allocs := testing.AllocsPerRun(5, func() {
		if err := pk.EncapsulateTo(ss, ct); err != nil {
			t.Fatal(err)
		}
	}); allocs != 0 {
		t.Fatalf("EncapsulateTo allocs = %v, want 0", allocs)
	}
	if allocs := testing.AllocsPerRun(5, func() {
		if err := sk.DecapsulateTo(ss, ct); err != nil {
			t.Fatal(err)
		}
	}); allocs != 0 {
		t.Fatalf("DecapsulateTo allocs = %v, want 0", allocs)
	}
	if allocs := testing.AllocsPerRun(50, func() {
		seed, err := sk.ExportSeed()
		if err != nil || len(seed) != params.SeedSize() {
			t.Fatalf("ExportSeed: len = %d, err = %v", len(seed), err)
		}
		clear(seed)
	}); allocs != 0 {
		t.Fatalf("ExportSeed allocs = %v, want 0", allocs)
	}
}
