package x448_test

import (
	"testing"

	"gosuda.org/pqc/curve/x448"
)

func BenchmarkX448KeyGen(b *testing.B) {
	b.ReportAllocs()
	for b.Loop() {
		sk, err := x448.GenerateKey()
		if err != nil {
			b.Fatal(err)
		}
		sk.Destroy()
	}
}

func BenchmarkX448NewPrivateKey(b *testing.B) {
	var seed [x448.SeedSize]byte
	seed[0] = 0x9a
	seed[55] = 0x6b
	b.ReportAllocs()
	for b.Loop() {
		sk, err := x448.NewPrivateKey(seed[:])
		if err != nil {
			b.Fatal(err)
		}
		sk.Destroy()
	}
}

func BenchmarkX448ECDHTo(b *testing.B) {
	skA, _ := x448.GenerateKey()
	skB, _ := x448.GenerateKey()
	defer skA.Destroy()
	defer skB.Destroy()
	pkB := skB.PublicKey()
	var ss [x448.SharedKeySize]byte
	b.ReportAllocs()
	b.ResetTimer()
	for b.Loop() {
		if err := skA.ECDHTo(ss[:], pkB); err != nil {
			b.Fatal(err)
		}
	}
}

func TestZeroAllocHotPath(t *testing.T) {
	skA, _ := x448.GenerateKey()
	skB, _ := x448.GenerateKey()
	defer skA.Destroy()
	defer skB.Destroy()
	pkB := skB.PublicKey()
	var ss [x448.SharedKeySize]byte
	var seed [x448.SeedSize]byte
	if allocs := testing.AllocsPerRun(50, func() {
		if err := skA.ECDHTo(ss[:], pkB); err != nil {
			t.Fatal(err)
		}
	}); allocs != 0 {
		t.Fatalf("ECDHTo allocs = %v, want 0", allocs)
	}
	if allocs := testing.AllocsPerRun(50, func() {
		if err := skA.SeedTo(seed[:]); err != nil {
			t.Fatal(err)
		}
	}); allocs != 0 {
		t.Fatalf("SeedTo allocs = %v, want 0", allocs)
	}
}
