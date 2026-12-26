package mldsaed25519_test

import (
	"testing"

	"gosuda.org/pqc/sign/hybrid/mldsaed25519"
)

func BenchmarkMLDSAEd25519(b *testing.B) {
	msg := []byte("composite mldsa65-ed25519 benchmark")
	sk, _ := mldsaed25519.GenerateKey()
	defer sk.Destroy()
	pk := sk.PublicKey()
	sig, _ := sk.SignDeterministic(msg, nil)

	b.Run("KeyGen", func(b *testing.B) {
		b.ReportAllocs()
		for b.Loop() {
			k, err := mldsaed25519.GenerateKey()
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
			if err := mldsaed25519.Verify(pk, msg, sig, nil); err != nil {
				b.Fatal(err)
			}
		}
	})
}
