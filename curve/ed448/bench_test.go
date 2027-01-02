package ed448_test

import (
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/curve/ed448"
)

func BenchmarkEd448KeyGen(b *testing.B) {
	b.ReportAllocs()
	for b.Loop() {
		sk, err := ed448.GenerateKey()
		if err != nil {
			b.Fatal(err)
		}
		sk.Destroy()
	}
}

func BenchmarkEd448SignWithOptions(b *testing.B) {
	sk, err := ed448.GenerateKey()
	if err != nil {
		b.Fatal(err)
	}
	defer sk.Destroy()
	msg := []byte("benchmark payload for RFC 8032 Ed448")
	opts := ed448.Options{Context: "ctx"}
	var sig [ed448.SignatureSize]byte
	b.ReportAllocs()
	b.ResetTimer()
	for b.Loop() {
		out, err := sk.SignWithOptions(msg, opts)
		if err != nil {
			b.Fatal(err)
		}
		copy(sig[:], out)
		pqc.ClearBytes(out)
	}
}

func BenchmarkEd448SignPreHash(b *testing.B) {
	sk, err := ed448.GenerateKey()
	if err != nil {
		b.Fatal(err)
	}
	defer sk.Destroy()
	msg := []byte("benchmark payload for RFC 8032 Ed448ph")
	ctx := []byte("ctx")
	var sig [ed448.SignatureSize]byte
	b.ReportAllocs()
	b.ResetTimer()
	for b.Loop() {
		out, err := sk.SignPreHash(msg, ctx)
		if err != nil {
			b.Fatal(err)
		}
		copy(sig[:], out)
		pqc.ClearBytes(out)
	}
}

func BenchmarkEd448SignReturned(b *testing.B) {
	sk, err := ed448.GenerateKey()
	if err != nil {
		b.Fatal(err)
	}
	defer sk.Destroy()
	msg := []byte("benchmark payload for RFC 8032 Ed448")
	b.ReportAllocs()
	b.ResetTimer()
	for b.Loop() {
		sig, err := sk.Sign(msg)
		if err != nil {
			b.Fatal(err)
		}
		pqc.ClearBytes(sig)
	}
}

func BenchmarkEd448SignPreHashReturned(b *testing.B) {
	sk, err := ed448.GenerateKey()
	if err != nil {
		b.Fatal(err)
	}
	defer sk.Destroy()
	msg := []byte("benchmark payload for RFC 8032 Ed448ph")
	b.ReportAllocs()
	b.ResetTimer()
	for b.Loop() {
		sig, err := sk.SignPreHash(msg, nil)
		if err != nil {
			b.Fatal(err)
		}
		pqc.ClearBytes(sig)
	}
}

func BenchmarkEd448Verify(b *testing.B) {
	sk, err := ed448.GenerateKey()
	if err != nil {
		b.Fatal(err)
	}
	defer sk.Destroy()
	pk := sk.PublicKey()
	msg := []byte("benchmark payload for RFC 8032 Ed448")
	sig, err := sk.Sign(msg)
	if err != nil {
		b.Fatal(err)
	}
	b.ReportAllocs()
	b.ResetTimer()
	for b.Loop() {
		if err := pk.Verify(msg, sig); err != nil {
			b.Fatal("verify failed")
		}
	}
}

func TestZeroAllocHotPath(t *testing.T) {
	sk, err := ed448.GenerateKey()
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	pk := sk.PublicKey()
	msg := []byte("zero-alloc ed448 hot path")
	ctx := []byte("ctx")

	var seed [ed448.SeedSize]byte
	var sig [ed448.SignatureSize]byte
	var phSig [ed448.SignatureSize]byte

	if allocs := testing.AllocsPerRun(20, func() {
		exported, err := sk.ExportSeed()
		if err != nil {
			t.Fatal(err)
		}
		copy(seed[:], exported)
		pqc.ClearBytes(exported)
	}); allocs != 0 {
		t.Fatalf("ExportSeed immediate allocs = %v, want 0", allocs)
	}
	if allocs := testing.AllocsPerRun(20, func() {
		out, err := sk.Sign(msg)
		if err != nil {
			t.Fatal(err)
		}
		copy(sig[:], out)
		pqc.ClearBytes(out)
	}); allocs != 0 {
		t.Fatalf("Sign allocs = %v, want 0", allocs)
	}
	if allocs := testing.AllocsPerRun(20, func() {
		out, err := sk.SignWithOptions(msg, ed448.Options{Context: "ctx"})
		if err != nil {
			t.Fatal(err)
		}
		copy(sig[:], out)
		pqc.ClearBytes(out)
	}); allocs != 0 {
		t.Fatalf("SignWithOptions allocs = %v, want 0", allocs)
	}
	if allocs := testing.AllocsPerRun(20, func() {
		out, err := sk.SignPreHash(msg, ctx)
		if err != nil {
			t.Fatal(err)
		}
		copy(phSig[:], out)
		pqc.ClearBytes(out)
	}); allocs != 0 {
		t.Fatalf("SignPreHash allocs = %v, want 0", allocs)
	}
	if allocs := testing.AllocsPerRun(20, func() {
		if err := pk.VerifyPreHash(msg, phSig[:], ctx); err != nil {
			t.Fatal(err)
		}
	}); allocs != 0 {
		t.Fatalf("VerifyPreHash allocs = %v, want 0", allocs)
	}
}

func BenchmarkEd448SeedExport(b *testing.B) {
	sk, err := ed448.GenerateKey()
	if err != nil {
		b.Fatal(err)
	}
	defer sk.Destroy()
	b.Run("reuse destination", func(b *testing.B) {
		var dst [ed448.SeedSize]byte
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
