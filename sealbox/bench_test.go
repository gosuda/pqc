package sealbox_test

import (
	"testing"

	"gosuda.org/pqc/sealbox"
)

func BenchmarkSealBox(b *testing.B) {
	pt := make([]byte, 1024)
	aad := []byte("sealbox-bench")
	for _, s := range []sealbox.Suite{sealbox.SuiteX448MLKEM1024AEGIS256(), sealbox.SuiteP384MLKEM1024AES256GCM()} {
		sk, _ := sealbox.GenerateKey(s)
		pk := sk.PublicKey()
		ct, _ := sealbox.Seal(pk, pt, aad)
		b.Run(s.Spec().Name+"/Seal", func(b *testing.B) {
			b.ReportAllocs()
			for b.Loop() {
				if _, err := sealbox.Seal(pk, pt, aad); err != nil {
					b.Fatal(err)
				}
			}
		})
		b.Run(s.Spec().Name+"/Open", func(b *testing.B) {
			b.ReportAllocs()
			for b.Loop() {
				if _, err := sealbox.Open(sk, ct, aad); err != nil {
					b.Fatal(err)
				}
			}
		})
		sk.Destroy()
	}
}
