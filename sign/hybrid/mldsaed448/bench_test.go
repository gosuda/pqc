package mldsaed448_test

import (
	"testing"

	"gosuda.org/pqc/sign/hybrid/mldsaed448"
)

func BenchmarkMLDSAEd448(b *testing.B) {
	msg := []byte("composite mldsa87-ed448 benchmark")
	sk, _ := mldsaed448.GenerateKey()
	defer sk.Destroy()
	pk := sk.PublicKey()
	sig, _ := sk.SignDeterministic(msg, nil)

	b.Run("KeyGen", func(b *testing.B) {
		b.ReportAllocs()
		for b.Loop() {
			k, err := mldsaed448.GenerateKey()
			if err != nil {
				b.Fatal(err)
			}
			k.Destroy()
		}
	})
	b.Run("SignDeterministic", func(b *testing.B) {
		b.ReportAllocs()
		for b.Loop() {
			if _, err := sk.SignDeterministic(msg, nil); err != nil {
				b.Fatal(err)
			}
		}
	})
	b.Run("Verify", func(b *testing.B) {
		b.ReportAllocs()
		for b.Loop() {
			if err := mldsaed448.Verify(pk, msg, sig, nil); err != nil {
				b.Fatal(err)
			}
		}
	})
}
