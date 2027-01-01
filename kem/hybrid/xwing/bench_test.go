package xwing_test

import (
	"bytes"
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

var seedByte byte

func BenchmarkXWingSeedExport(b *testing.B) {
	sk, err := xwing.GenerateKey()
	if err != nil {
		b.Fatal(err)
	}
	defer sk.Destroy()
	want, err := sk.ExportSeed()
	if err != nil {
		b.Fatal(err)
	}
	b.Run("immediate", func(b *testing.B) {
		b.ReportAllocs()
		for range b.N {
			seed, err := sk.ExportSeed()
			if err != nil {
				b.Fatalf("ExportSeed: %v", err)
			}
			seedByte = seed[0]
			clear(seed)
		}
	})
	b.Run("retain", func(b *testing.B) {
		var dst [16][]byte
		b.ReportAllocs()
		i := 0
		for range b.N {
			seed, err := sk.ExportSeed()
			if err != nil {
				b.Fatal(err)
			}
			dst[i%len(dst)] = seed
			i++
		}
		if !bytes.Equal(dst[(i-1)%len(dst)], want) {
			b.Fatal("unexpected retained seed")
		}
	})
}

func TestZeroAllocExportSeed(t *testing.T) {
	sk, err := xwing.GenerateKey()
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	if allocs := testing.AllocsPerRun(50, func() {
		seed, err := sk.ExportSeed()
		if err != nil {
			t.Fatal(err)
		}
		seedByte = seed[0]
		clear(seed)
	}); allocs != 0 {
		t.Fatalf("ExportSeed allocs = %v, want 0", allocs)
	}
}
