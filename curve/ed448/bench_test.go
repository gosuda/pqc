package ed448_test

import (
	"testing"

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

func BenchmarkEd448SignWithContextTo(b *testing.B) {
	sk, err := ed448.GenerateKey()
	if err != nil {
		b.Fatal(err)
	}
	defer sk.Destroy()
	msg := []byte("benchmark payload for RFC 8032 Ed448")
	var sig [ed448.SignatureSize]byte
	b.ReportAllocs()
	b.ResetTimer()
	for b.Loop() {
		if err := sk.SignWithContextTo(sig[:], msg, nil); err != nil {
			b.Fatal(err)
		}
	}
}

func BenchmarkEd448SignPreHashTo(b *testing.B) {
	sk, err := ed448.GenerateKey()
	if err != nil {
		b.Fatal(err)
	}
	defer sk.Destroy()
	msg := []byte("benchmark payload for RFC 8032 Ed448ph")
	var sig [ed448.SignatureSize]byte
	b.ReportAllocs()
	b.ResetTimer()
	for b.Loop() {
		if err := sk.SignPreHashTo(sig[:], msg, nil); err != nil {
			b.Fatal(err)
		}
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
	sig, err := sk.SignWithContext(msg, nil)
	if err != nil {
		b.Fatal(err)
	}
	b.ReportAllocs()
	b.ResetTimer()
	for b.Loop() {
		if !pk.Verify(msg, sig) {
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
	opts := &ed448.Options{PreHash: true, Context: "ctx"}

	var seed [ed448.SeedSize]byte
	var sig [ed448.SignatureSize]byte
	var phSig [ed448.SignatureSize]byte

	if allocs := testing.AllocsPerRun(20, func() {
		if err := sk.SeedTo(seed[:]); err != nil {
			t.Fatal(err)
		}
	}); allocs != 0 {
		t.Fatalf("SeedTo allocs = %v, want 0", allocs)
	}
	if allocs := testing.AllocsPerRun(20, func() {
		if err := sk.SignWithContextTo(sig[:], msg, ctx); err != nil {
			t.Fatal(err)
		}
	}); allocs != 0 {
		t.Fatalf("SignWithContextTo allocs = %v, want 0", allocs)
	}
	if allocs := testing.AllocsPerRun(20, func() {
		if err := sk.SignPreHashTo(phSig[:], msg, ctx); err != nil {
			t.Fatal(err)
		}
	}); allocs != 0 {
		t.Fatalf("SignPreHashTo allocs = %v, want 0", allocs)
	}
	if allocs := testing.AllocsPerRun(20, func() {
		if err := pk.VerifyWithOptions(msg, phSig[:], opts); err != nil {
			t.Fatal(err)
		}
	}); allocs != 0 {
		t.Fatalf("VerifyWithOptions allocs = %v, want 0", allocs)
	}
}
