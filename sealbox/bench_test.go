package sealbox_test

import (
	"testing"

	"gosuda.org/pqc/sealbox"
)

func BenchmarkSealBox(b *testing.B) {
	pt := make([]byte, 1024)
	aad := []byte("sealbox-bench")
	psk, _ := sealbox.GeneratePSK()
	defer psk.Destroy()
	for _, s := range []sealbox.Suite{sealbox.Default(), sealbox.FIPS()} {
		sk, _ := s.GenerateKey()
		pk := sk.PublicKey()
		ct, _ := pk.Seal(pt, aad)
		pskCT, _ := pk.SealWithPSK(psk, pt, aad)
		b.Run(s.Spec().Name+"/Seal", func(b *testing.B) {
			b.ReportAllocs()
			for b.Loop() {
				if _, err := pk.Seal(pt, aad); err != nil {
					b.Fatal(err)
				}
			}
		})
		b.Run(s.Spec().Name+"/Open", func(b *testing.B) {
			b.ReportAllocs()
			for b.Loop() {
				if _, err := sk.Open(ct, aad); err != nil {
					b.Fatal(err)
				}
			}
		})
		b.Run(s.Spec().Name+"/SealWithPSK", func(b *testing.B) {
			b.ReportAllocs()
			for b.Loop() {
				if _, err := pk.SealWithPSK(psk, pt, aad); err != nil {
					b.Fatal(err)
				}
			}
		})
		b.Run(s.Spec().Name+"/OpenWithPSK", func(b *testing.B) {
			b.ReportAllocs()
			for b.Loop() {
				if _, err := sk.OpenWithPSK(psk, pskCT, aad); err != nil {
					b.Fatal(err)
				}
			}
		})
		sk.Destroy()
	}
}
