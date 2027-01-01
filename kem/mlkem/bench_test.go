package mlkem_test

import (
	"bytes"
	"crypto/fips140"
	"testing"

	"gosuda.org/pqc/kem/mlkem"
)

func BenchmarkMLKEM(b *testing.B) {
	for _, params := range []mlkem.Parameters{mlkem.MLKEM512(), mlkem.MLKEM768(), mlkem.MLKEM1024()} {
		b.Run(params.String()+"/KeyGen", func(b *testing.B) {
			b.ReportAllocs()
			for b.Loop() {
				sk, err := mlkem.GenerateKey(params)
				if err != nil {
					b.Fatal(err)
				}
				sk.Destroy()
			}
		})
		sk, _ := mlkem.GenerateKey(params)
		pk := sk.PublicKey()
		ss := make([]byte, mlkem.SharedKeySize)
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

func BenchmarkMLKEMSeedExport(b *testing.B) {
	sk, err := mlkem.GenerateKey(mlkem.MLKEM768())
	if err != nil {
		b.Fatal(err)
	}
	defer sk.Destroy()
	var buf [mlkem.SeedSize]byte
	b.Run("ExportSeedImmediate", func(b *testing.B) {
		b.ReportAllocs()
		for b.Loop() {
			seed, err := sk.ExportSeed()
			if err != nil {
				b.Fatal(err)
			}
			copy(buf[:], seed)
			clear(seed)
		}
	})
	b.Run("ExportSeedRetained", func(b *testing.B) {
		b.ReportAllocs()
		recent := make([][]byte, 8)
		i := 0
		for b.Loop() {
			seed, err := sk.ExportSeed()
			if err != nil {
				b.Fatal(err)
			}
			clear(recent[i])
			recent[i] = seed
			i = (i + 1) % len(recent)
		}
		for _, seed := range recent {
			clear(seed)
		}
	})
}

func TestZeroAllocHotPath(t *testing.T) {
	if fips140.Enabled() {
		t.Skip("fips140 mode delegates to stdlib allocating wrappers")
	}
	if raceEnabled {
		t.Skip("race detector instrumentation adds heap allocations")
	}
	for _, params := range []mlkem.Parameters{mlkem.MLKEM512(), mlkem.MLKEM768(), mlkem.MLKEM1024()} {
		sk, err := mlkem.GenerateKey(params)
		if err != nil {
			t.Fatal(err)
		}
		pk := sk.PublicKey()
		ss := make([]byte, mlkem.SharedKeySize)
		ct := make([]byte, params.CiphertextSize())
		if allocs := testing.AllocsPerRun(50, func() {
			if err := pk.EncapsulateTo(ss, ct); err != nil {
				t.Fatal(err)
			}
		}); allocs != 0 {
			t.Fatalf("%s EncapsulateTo allocs = %v, want 0", params, allocs)
		}
		if allocs := testing.AllocsPerRun(50, func() {
			if err := sk.DecapsulateTo(ss, ct); err != nil {
				t.Fatal(err)
			}
		}); allocs != 0 {
			t.Fatalf("%s DecapsulateTo allocs = %v, want 0", params, allocs)
		}
		checkMLKEMSeedExportAllocs(t, sk)
		sk.Destroy()
	}
}

func checkMLKEMSeedExportAllocs(t *testing.T, sk *mlkem.PrivateKey) {
	t.Helper()
	want, err := sk.ExportSeed()
	if err != nil {
		t.Fatal(err)
	}
	defer clear(want)
	var dst [mlkem.SeedSize]byte
	if allocs := testing.AllocsPerRun(50, func() {
		seed, err := sk.ExportSeed()
		if err != nil {
			t.Fatal(err)
		}
		copy(dst[:], seed)
		clear(seed)
	}); !raceEnabled && allocs != 0 {
		t.Fatalf("%s ExportSeed allocs = %v, want 0", sk.Parameters(), allocs)
	}
	if !bytes.Equal(dst[:], want) {
		t.Fatal("ExportSeed did not return an independent copy")
	}
}
