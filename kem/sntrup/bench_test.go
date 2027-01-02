package sntrup_test

import (
	"testing"

	"gosuda.org/pqc/kem/sntrup"
)

func BenchmarkKeyGen(b *testing.B) {
	for _, params := range []sntrup.Parameters{sntrup.SNTRUP761(), sntrup.SNTRUP1013(), sntrup.SNTRUP1277()} {
		b.Run(params.String(), func(b *testing.B) {
			b.ReportAllocs()
			for b.Loop() {
				sk, err := sntrup.GenerateKey(params)
				if err != nil {
					b.Fatal(err)
				}
				sk.Destroy()
			}
		})
	}
}

func BenchmarkSNTRUP761(b *testing.B) {
	params := sntrup.SNTRUP761()
	b.Run("KeyGen", func(b *testing.B) {
		b.ReportAllocs()
		for b.Loop() {
			sk, err := sntrup.GenerateKey(params)
			if err != nil {
				b.Fatal(err)
			}
			sk.Destroy()
		}
	})
	sk, _ := sntrup.GenerateKey(params)
	defer sk.Destroy()
	pk := sk.PublicKey()
	ss := make([]byte, sntrup.SharedKeySize)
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
	params := sntrup.SNTRUP761()
	sk, err := sntrup.GenerateKey(params)
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	pk := sk.PublicKey()
	ss := make([]byte, sntrup.SharedKeySize)
	ct := make([]byte, params.CiphertextSize())
	if allocs := testing.AllocsPerRun(20, func() {
		if err := pk.EncapsulateTo(ss, ct); err != nil {
			t.Fatal(err)
		}
	}); allocs != 0 {
		t.Fatalf("EncapsulateTo allocs = %v, want 0", allocs)
	}
	if allocs := testing.AllocsPerRun(20, func() {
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
