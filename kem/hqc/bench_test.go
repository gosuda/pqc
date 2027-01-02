package hqc_test

import (
	"testing"

	"gosuda.org/pqc/kem/hqc"
)

func BenchmarkHQC(b *testing.B) {
	for _, params := range []hqc.Parameters{hqc.HQC1(), hqc.HQC3(), hqc.HQC5()} {
		b.Run(params.String()+"/KeyGen", func(b *testing.B) {
			b.ReportAllocs()
			for b.Loop() {
				sk, err := hqc.GenerateKey(params)
				if err != nil {
					b.Fatal(err)
				}
				sk.Destroy()
			}
		})
		sk, _ := hqc.GenerateKey(params)
		pk := sk.PublicKey()
		ss := make([]byte, hqc.SharedKeySize)
		ct := make([]byte, params.CiphertextSize())
		b.Run(params.String()+"/EncapsulateTo", func(b *testing.B) {
			b.ReportAllocs()
			for b.Loop() {
				if err := pk.EncapsulateTo(ss, ct); err != nil {
					b.Fatal(err)
				}
			}
		})
		_ = pk.EncapsulateTo(ss, ct)
		b.Run(params.String()+"/DecapsulateTo", func(b *testing.B) {
			b.ReportAllocs()
			for b.Loop() {
				if err := sk.DecapsulateTo(ss, ct); err != nil {
					b.Fatal(err)
				}
			}
		})
		sk.Destroy()
	}
}

func TestZeroAllocHotPath(t *testing.T) {
	if raceEnabled {
		t.Skip("race detector instrumentation adds heap allocations")
	}
	params := hqc.HQC1()
	sk, err := hqc.GenerateKey(params)
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	pk := sk.PublicKey()
	ss := make([]byte, hqc.SharedKeySize)
	ct := make([]byte, params.CiphertextSize())
	if allocs := testing.AllocsPerRun(10, func() {
		if err := pk.EncapsulateTo(ss, ct); err != nil {
			t.Fatal(err)
		}
	}); allocs != 0 {
		t.Fatalf("EncapsulateTo allocs = %v, want 0", allocs)
	}
	if allocs := testing.AllocsPerRun(10, func() {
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
