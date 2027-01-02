package x448_test

import (
	"testing"

	"gosuda.org/pqc"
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

func BenchmarkX448ImportSeed(b *testing.B) {
	var seed [x448.SeedSize]byte
	seed[0] = 0x9a
	seed[55] = 0x6b
	b.ReportAllocs()
	for b.Loop() {
		sk, err := x448.ImportSeed(seed[:])
		if err != nil {
			b.Fatal(err)
		}
		sk.Destroy()
	}
}

func BenchmarkX448ECDH(b *testing.B) {
	skA, _ := x448.GenerateKey()
	skB, _ := x448.GenerateKey()
	defer skA.Destroy()
	defer skB.Destroy()
	pkB := skB.PublicKey()
	var ss [x448.SharedKeySize]byte
	b.ReportAllocs()
	b.ResetTimer()
	for b.Loop() {
		out, err := skA.ECDH(pkB)
		if err != nil {
			b.Fatal(err)
		}
		copy(ss[:], out)
		pqc.ClearBytes(out)
	}
}

func BenchmarkX448ECDHReturned(b *testing.B) {
	skA, err := x448.GenerateKey()
	if err != nil {
		b.Fatal(err)
	}
	defer skA.Destroy()
	skB, err := x448.GenerateKey()
	if err != nil {
		b.Fatal(err)
	}
	defer skB.Destroy()
	pkB := skB.PublicKey()
	b.ReportAllocs()
	b.ResetTimer()
	for b.Loop() {
		ss, err := skA.ECDH(pkB)
		if err != nil {
			b.Fatal(err)
		}
		pqc.ClearBytes(ss)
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
		out, err := skA.ECDH(pkB)
		if err != nil {
			t.Fatal(err)
		}
		copy(ss[:], out)
		pqc.ClearBytes(out)
	}); allocs != 0 {
		t.Fatalf("ECDH allocs = %v, want 0", allocs)
	}
	if allocs := testing.AllocsPerRun(50, func() {
		exported, err := skA.ExportSeed()
		if err != nil {
			t.Fatal(err)
		}
		copy(seed[:], exported)
		pqc.ClearBytes(exported)
	}); allocs != 0 {
		t.Fatalf("ExportSeed immediate allocs = %v, want 0", allocs)
	}
}

func BenchmarkX448SeedExport(b *testing.B) {
	sk, err := x448.GenerateKey()
	if err != nil {
		b.Fatal(err)
	}
	defer sk.Destroy()
	b.Run("reuse destination", func(b *testing.B) {
		var dst [x448.SeedSize]byte
		b.ReportAllocs()
		for b.Loop() {
			seed, err := sk.ExportSeed()
			if err != nil {
				b.Fatal(err)
			}
			copy(dst[:], seed)
			pqc.ClearBytes(seed)
		}
	})
	b.Run("immediate", func(b *testing.B) {
		b.ReportAllocs()
		for b.Loop() {
			seed, err := sk.ExportSeed()
			if err != nil {
				b.Fatal(err)
			}
			pqc.ClearBytes(seed)
		}
	})
	b.Run("retained", func(b *testing.B) {
		b.ReportAllocs()
		for b.Loop() {
			seed, err := sk.ExportSeed()
			if err != nil {
				b.Fatal(err)
			}
			pqc.ClearBytes(retainedSeed)
			retainedSeed = seed
		}
		pqc.ClearBytes(retainedSeed)
		retainedSeed = nil
	})
}

var retainedSeed []byte
