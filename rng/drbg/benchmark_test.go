package drbg

import (
	"crypto/fips140"
	"testing"
)

func BenchmarkDRBG(b *testing.B) {
	if fips140.Enforced() {
		b.Skip("local DRBG is denied by strict FIPS policy")
	}
	for _, tc := range profiles() {
		b.Run(tc.name, func(b *testing.B) {
			b.Run("initDestroy", func(b *testing.B) {
				b.ReportAllocs()
				for b.Loop() {
					// The benchmark includes a wipe so no generator is left live.
					g, err := New(tc.profile)
					if err != nil {
						b.Fatal(err)
					}
					g.Destroy()
				}
			})
			b.Run("generate32", func(b *testing.B) {
				g := benchmarkGenerator(b, tc.profile)
				defer g.Destroy()
				var dst [32]byte
				b.ReportAllocs()
				b.SetBytes(int64(len(dst)))
				for b.Loop() {
					if err := g.GenerateRandom(dst[:]); err != nil {
						b.Fatal(err)
					}
				}
			})
			b.Run("reseed", func(b *testing.B) {
				g := benchmarkGenerator(b, tc.profile)
				defer g.Destroy()
				b.ReportAllocs()
				for b.Loop() {
					if err := g.Reseed(); err != nil {
						b.Fatal(err)
					}
				}
			})
			b.Run("shared32", func(b *testing.B) {
				g := benchmarkGenerator(b, tc.profile)
				defer g.Destroy()
				b.ReportAllocs()
				b.SetBytes(32)
				b.ResetTimer()
				b.RunParallel(func(pb *testing.PB) { benchmarkGenerate(b, pb, g) })
			})
			b.Run("perWorker32", func(b *testing.B) {
				b.ReportAllocs()
				b.SetBytes(32)
				b.RunParallel(func(pb *testing.PB) {
					g, err := New(tc.profile)
					if err != nil {
						b.Error(err)
						return
					}
					defer g.Destroy()
					benchmarkGenerate(b, pb, g)
				})
			})
		})
	}
}

func benchmarkGenerator(b *testing.B, p Profile) *Generator {
	b.Helper()
	g, err := New(p)
	if err != nil {
		b.Fatal(err)
	}
	return g
}

func benchmarkGenerate(b *testing.B, pb *testing.PB, g *Generator) {
	b.Helper()
	var dst [32]byte
	for pb.Next() {
		if err := g.GenerateRandom(dst[:]); err != nil {
			b.Error(err)
			return
		}
	}
}
