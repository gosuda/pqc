package xwing_test

import (
	"testing"

	"gosuda.org/pqc/kem/hybrid/xwing"
)

func BenchmarkXWingKeyGen(b *testing.B) {
	b.ReportAllocs()
	for b.Loop() {
		sk, err := xwing.GenerateKey()
		if err != nil {
			b.Fatal(err)
		}
		sk.Destroy()
	}
}

func BenchmarkXWingEncapsulateTo(b *testing.B) {
	sk, _ := xwing.GenerateKey()
	defer sk.Destroy()
	pk := sk.PublicKey()
	var ss [xwing.SharedKeySize]byte
	var ct [xwing.CiphertextSize]byte
	b.ReportAllocs()
	b.ResetTimer()
	for b.Loop() {
		if err := pk.EncapsulateTo(ss[:], ct[:]); err != nil {
			b.Fatal(err)
		}
	}
}

func BenchmarkXWingDecapsulateTo(b *testing.B) {
	sk, _ := xwing.GenerateKey()
	defer sk.Destroy()
	var ss [xwing.SharedKeySize]byte
	var ct [xwing.CiphertextSize]byte
	_ = sk.PublicKey().EncapsulateTo(ss[:], ct[:])
	b.ReportAllocs()
	b.ResetTimer()
	for b.Loop() {
		if err := sk.DecapsulateTo(ss[:], ct[:]); err != nil {
			b.Fatal(err)
		}
	}
}

func TestZeroAllocSeedTo(t *testing.T) {
	sk, err := xwing.GenerateKey()
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	var seed [xwing.SeedSize]byte
	if allocs := testing.AllocsPerRun(50, func() {
		if err := sk.SeedTo(seed[:]); err != nil {
			t.Fatal(err)
		}
	}); allocs != 0 {
		t.Fatalf("SeedTo allocs = %v, want 0", allocs)
	}
}
