package mldsa_test

import (
	"testing"

	"gosuda.org/pqc/sign/mldsa"
)

func BenchmarkMLDSA(b *testing.B) {
	msg := []byte("benchmark payload for FIPS 204 ML-DSA")
	for _, params := range []mldsa.Parameters{mldsa.MLDSA44(), mldsa.MLDSA65(), mldsa.MLDSA87()} {
		b.Run(params.String()+"/KeyGen", func(b *testing.B) {
			b.ReportAllocs()
			for b.Loop() {
				sk, err := mldsa.GenerateKey(params)
				if err != nil {
					b.Fatal(err)
				}
				sk.Destroy()
			}
		})
		sk, _ := mldsa.GenerateKey(params)
		pk := sk.PublicKey()
		sig, _ := sk.SignDeterministic(msg, nil)
		b.Run(params.String()+"/SignDeterministic", func(b *testing.B) {
			b.ReportAllocs()
			for b.Loop() {
				if _, err := sk.SignDeterministic(msg, nil); err != nil {
					b.Fatal(err)
				}
			}
		})
		b.Run(params.String()+"/Verify", func(b *testing.B) {
			b.ReportAllocs()
			for b.Loop() {
				if err := mldsa.Verify(pk, msg, sig, nil); err != nil {
					b.Fatal(err)
				}
			}
		})
		sk.Destroy()
	}
}

func TestZeroAllocSeedTo(t *testing.T) {
	sk, err := mldsa.GenerateKey(mldsa.MLDSA65())
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	var seed [mldsa.SeedSize]byte
	if allocs := testing.AllocsPerRun(50, func() {
		if err := sk.SeedTo(seed[:]); err != nil {
			t.Fatal(err)
		}
	}); allocs != 0 {
		t.Fatalf("SeedTo allocs = %v, want 0", allocs)
	}
}
