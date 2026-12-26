package hpke_test

import (
	"crypto/fips140"
	"testing"

	"gosuda.org/pqc/hpke"
)

func BenchmarkHPKE(b *testing.B) {
	pt := make([]byte, 1024)
	aad := []byte("hpke-bench")
	sk, _ := hpke.MLKEM768().GenerateKey()
	defer sk.Destroy()
	enc, sender, _ := hpke.NewSender(sk.PublicKey(), hpke.HKDFSHA256(), hpke.AES256GCM(), []byte("info"))
	defer sender.Destroy()
	recip, _ := hpke.NewRecipient(enc, sk, hpke.HKDFSHA256(), hpke.AES256GCM(), []byte("info"))
	defer recip.Destroy()
	ctBuf := make([]byte, 0, len(pt)+32)
	ptBuf := make([]byte, 0, len(pt))

	b.Run("AppendSealOpen", func(b *testing.B) {
		b.ReportAllocs()
		for b.Loop() {
			var err error
			ctBuf, err = sender.AppendSeal(ctBuf[:0], aad, pt)
			if err != nil {
				b.Fatal(err)
			}
			ptBuf, err = recip.AppendOpen(ptBuf[:0], aad, ctBuf)
			if err != nil {
				b.Fatal(err)
			}
		}
	})
}

func TestZeroAllocSteadyStateAppendSealOpen(t *testing.T) {
	if fips140.Enabled() {
		t.Skip("fips140 delegates to stdlib allocating Seal/Open")
	}
	sk, err := hpke.MLKEM768().GenerateKey()
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	enc, sender, err := hpke.NewSender(sk.PublicKey(), hpke.HKDFSHA256(), hpke.AES256GCM(), []byte("info"))
	if err != nil {
		t.Fatal(err)
	}
	defer sender.Destroy()
	recip, err := hpke.NewRecipient(enc, sk, hpke.HKDFSHA256(), hpke.AES256GCM(), []byte("info"))
	if err != nil {
		t.Fatal(err)
	}
	defer recip.Destroy()

	pt := make([]byte, 256)
	aad := []byte("aad")
	ctBuf := make([]byte, 0, len(pt)+32)
	ptBuf := make([]byte, 0, len(pt))
	if allocs := testing.AllocsPerRun(50, func() {
		var err error
		ctBuf, err = sender.AppendSeal(ctBuf[:0], aad, pt)
		if err != nil {
			t.Fatal(err)
		}
		ptBuf, err = recip.AppendOpen(ptBuf[:0], aad, ctBuf)
		if err != nil {
			t.Fatal(err)
		}
	}); allocs != 0 {
		t.Fatalf("steady-state HPKE AppendSeal+AppendOpen allocs = %v, want 0", allocs)
	}
}
