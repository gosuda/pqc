package keycost_test

import (
	"crypto/rand"
	"runtime"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/kem/mlkem"
	"gosuda.org/pqc/rng"
	"gosuda.org/pqc/sign/mldsa"
)

type provider struct{}

func (provider) GenerateRandom(b []byte) error { _, err := rand.Read(b); return err }

func must[T any](v T, err error) T {
	if err != nil {
		panic(err)
	}
	return v
}

func retained[T interface{ Destroy() }](b *testing.B, create func() T) {
	const count = 64
	b.StopTimer()
	var keys [count]T
	var before, after runtime.MemStats
	runtime.GC()
	runtime.ReadMemStats(&before)
	for i := range keys {
		keys[i] = create()
	}
	runtime.GC()
	runtime.ReadMemStats(&after)
	b.ReportMetric((float64(after.HeapAlloc)-float64(before.HeapAlloc))/count, "heap-B/key")
	for _, key := range keys {
		key.Destroy()
	}
	b.StartTimer()
	for range b.N {
		create().Destroy()
	}
}

func BenchmarkKeyOwnership(b *testing.B) {
	for _, p := range []mlkem.Parameters{mlkem.MLKEM512(), mlkem.MLKEM768(), mlkem.MLKEM1024()} {
		b.Run(p.String(), func(b *testing.B) { retained(b, func() *mlkem.PrivateKey { return must(mlkem.GenerateKey(p)) }) })
	}
	for _, p := range []mldsa.Parameters{mldsa.MLDSA44(), mldsa.MLDSA65(), mldsa.MLDSA87()} {
		b.Run(p.String(), func(b *testing.B) { retained(b, func() *mldsa.PrivateKey { return must(mldsa.GenerateKey(p)) }) })
	}
}

func BenchmarkKeySharing(b *testing.B) {
	for _, mode := range []string{"shared", "private"} {
		b.Run("Sign/"+mode, func(b *testing.B) {
			create := func() *mldsa.PrivateKey { return must(mldsa.GenerateKey(mldsa.MLDSA65())) }
			common := create()
			defer common.Destroy()
			msg := make([]byte, 64)
			b.ResetTimer()
			b.RunParallel(func(pb *testing.PB) {
				sk := common
				if mode == "private" {
					sk = create()
					defer sk.Destroy()
				}
				for pb.Next() {
					if _, err := sk.Sign(msg); err != nil {
						b.Error(err)
						return
					}
				}
			})
		})
		b.Run("Decapsulate/"+mode, func(b *testing.B) {
			p := mlkem.MLKEM768()
			common := must(mlkem.GenerateKey(p))
			defer common.Destroy()
			seed := must(common.ExportSeed())
			defer pqc.ClearBytes(seed)
			ss, ct, err := common.PublicKey().Encapsulate()
			if err != nil {
				b.Fatal(err)
			}
			pqc.ClearBytes(ss)
			b.ResetTimer()
			b.RunParallel(func(pb *testing.PB) {
				sk := common
				if mode == "private" {
					sk = must(p.ImportSeed(seed))
					defer sk.Destroy()
				}
				for pb.Next() {
					pqc.ClearBytes(must(sk.Decapsulate(ct)))
				}
			})
		})
	}
}

func BenchmarkProvider(b *testing.B) {
	var external rng.Provider = provider{}
	p := mlkem.MLKEM768()
	sk := must(mlkem.GenerateKey(p))
	defer sk.Destroy()
	pk := sk.PublicKey()
	b.Run("Fill32", func(b *testing.B) {
		var dst [32]byte
		defer pqc.ClearBytes(dst[:])
		for b.Loop() {
			if err := external.GenerateRandom(dst[:]); err != nil {
				b.Fatal(err)
			}
		}
	})
	for _, mode := range []string{"default", "explicit"} {
		b.Run("KeyGen/"+mode, func(b *testing.B) {
			for b.Loop() {
				if mode == "default" {
					must(mlkem.GenerateKey(p)).Destroy()
				} else {
					must(mlkem.GenerateKeyWithRNG(p, external)).Destroy()
				}
			}
		})
		b.Run("Encapsulate/"+mode, func(b *testing.B) {
			for b.Loop() {
				var ss []byte
				var err error
				if mode == "default" {
					ss, _, err = pk.Encapsulate()
				} else {
					ss, _, err = pk.EncapsulateWithRNG(external)
				}
				if err != nil {
					b.Fatal(err)
				}
				pqc.ClearBytes(ss)
			}
		})
	}
}

//go:noinline
func optionBytes(o mldsa.Options) int {
	if o.RNG != nil {
		return len(o.Context) + 1
	}
	return len(o.Context)
}

func BenchmarkOptions(b *testing.B) {
	for name, opts := range map[string]mldsa.Options{"zero": {}, "context": {Context: "v3"}, "provider": {Context: "v3", RNG: provider{}}} {
		b.Run(name, func(b *testing.B) {
			for b.Loop() {
				optionBytes(opts)
			}
		})
	}
}
