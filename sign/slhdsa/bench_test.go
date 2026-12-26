package slhdsa_test

import (
	"testing"

	"gosuda.org/pqc/sign/slhdsa"
)

func BenchmarkSLHDSASHAKE128fKeyGen(b *testing.B) {
	var seed [48]byte
	for i := range seed {
		seed[i] = byte(i + 1)
	}
	b.ResetTimer()
	for b.Loop() {
		sk, err := slhdsa.NewPrivateKeyFromSeed(slhdsa.SLHDSASHAKE_128f(), seed[:])
		if err != nil {
			b.Fatal(err)
		}
		sk.Destroy()
	}
}

func BenchmarkSLHDSASHAKE128fSign(b *testing.B) {
	var seed [48]byte
	for i := range seed {
		seed[i] = byte(i + 1)
	}
	sk, err := slhdsa.NewPrivateKeyFromSeed(slhdsa.SLHDSASHAKE_128f(), seed[:])
	if err != nil {
		b.Fatal(err)
	}
	defer sk.Destroy()
	msg := []byte("benchmark-slhdsa-shake-128f")
	b.ResetTimer()
	for b.Loop() {
		if _, err := sk.SignDeterministic(msg, nil); err != nil {
			b.Fatal(err)
		}
	}
}

func BenchmarkSLHDSASHAKE128fVerify(b *testing.B) {
	var seed [48]byte
	for i := range seed {
		seed[i] = byte(i + 1)
	}
	sk, err := slhdsa.NewPrivateKeyFromSeed(slhdsa.SLHDSASHAKE_128f(), seed[:])
	if err != nil {
		b.Fatal(err)
	}
	defer sk.Destroy()
	msg := []byte("benchmark-slhdsa-shake-128f")
	sig, err := sk.SignDeterministic(msg, nil)
	if err != nil {
		b.Fatal(err)
	}
	pk := sk.PublicKey()
	b.ResetTimer()
	for b.Loop() {
		if err := slhdsa.Verify(pk, msg, sig, nil); err != nil {
			b.Fatal(err)
		}
	}
}
