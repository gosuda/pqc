package mldsa_test

import (
	"crypto/fips140"
	"crypto/rand"
	"testing"

	"gosuda.org/pqc"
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
		sig, _ := sk.SignDeterministic(msg)
		b.Run(params.String()+"/SignDeterministic", func(b *testing.B) {
			b.ReportAllocs()
			for b.Loop() {
				if _, err := sk.SignDeterministic(msg); err != nil {
					b.Fatal(err)
				}
			}
		})
		b.Run(params.String()+"/Verify", func(b *testing.B) {
			b.ReportAllocs()
			for b.Loop() {
				if err := pk.Verify(msg, sig); err != nil {
					b.Fatal(err)
				}
			}
		})
		sk.Destroy()
	}
}

var (
	heldSeed   []byte
	reusedSeed [mldsa.SeedSize]byte
)

func BenchmarkMLDSASeedExport(b *testing.B) {
	sk, err := mldsa.GenerateKey(mldsa.MLDSA65())
	if err != nil {
		b.Fatal(err)
	}
	defer sk.Destroy()
	b.Run("Reuse", func(b *testing.B) {
		b.ReportAllocs()
		for b.Loop() {
			seed, err := sk.ExportSeed()
			if err != nil {
				b.Fatal(err)
			}
			copy(reusedSeed[:], seed)
			clear(seed)
		}
		clear(reusedSeed[:])
	})
	b.Run("Consume", func(b *testing.B) {
		b.ReportAllocs()
		for b.Loop() {
			seed, err := sk.ExportSeed()
			if err != nil {
				b.Fatal(err)
			}
			clear(seed)
		}
	})
	b.Run("Retain", func(b *testing.B) {
		b.ReportAllocs()
		for b.Loop() {
			seed, err := sk.ExportSeed()
			if err != nil {
				b.Fatal(err)
			}
			heldSeed = seed
		}
		clear(heldSeed)
		heldSeed = nil
	})
}

func BenchmarkMLDSASignOptions(b *testing.B) {
	sk, err := mldsa.GenerateKey(mldsa.MLDSA65())
	if err != nil {
		b.Fatal(err)
	}
	defer sk.Destroy()
	signer := sk.AsSigner()
	calls := []struct {
		name string
		sign func([]byte) ([]byte, error)
	}{
		{"Sign", sk.Sign},
		{"ZeroOptions", func(msg []byte) ([]byte, error) { return sk.SignWithOptions(msg, mldsa.Options{}) }},
		{"Context", func(msg []byte) ([]byte, error) { return sk.SignWithOptions(msg, mldsa.Options{Context: "bench"}) }},
		{"Deterministic", sk.SignDeterministic},
		{"Adapter", func(msg []byte) ([]byte, error) { return signer.Sign(nil, msg, nil) }},
	}
	if !fips140.Enforced() && sk.Support(pqc.OpSign).Backend == pqc.BackendLocal {
		b.Run("ContextProvider", func(b *testing.B) {
			opts := mldsa.Options{Context: "bench", RNG: entropyFunc(func(dst []byte) error { _, err := rand.Read(dst); return err })}
			benchSign(b, func(msg []byte) ([]byte, error) { return sk.SignWithOptions(msg, opts) })
		})
	}
	for _, call := range calls {
		b.Run(call.name, func(b *testing.B) { benchSign(b, call.sign) })
	}
}

func benchSign(b *testing.B, sign func([]byte) ([]byte, error)) {
	b.Helper()
	msg := []byte("benchmark payload for FIPS 204 ML-DSA")
	b.ReportAllocs()
	for b.Loop() {
		if _, err := sign(msg); err != nil {
			b.Fatal(err)
		}
	}
}

func TestZeroAllocSeedExport(t *testing.T) {
	sk, err := mldsa.GenerateKey(mldsa.MLDSA65())
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	if allocs := testing.AllocsPerRun(50, func() {
		seed, err := sk.ExportSeed()
		if err != nil {
			t.Fatal(err)
		}
		copy(reusedSeed[:], seed)
		clear(seed)
	}); allocs != 0 {
		t.Fatalf("ExportSeed with caller buffer: %v allocs, want 0", allocs)
	}
	clear(reusedSeed[:])
}
