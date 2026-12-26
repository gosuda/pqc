package psk_test

import (
	"testing"

	"gosuda.org/pqc/authbox/psk"
)

func BenchmarkAuthBoxPSK(b *testing.B) {
	pt := make([]byte, 1024)
	aad := []byte("authbox-psk-bench")
	s := psk.SuiteX448MLKEM1024AEGIS256()
	k, _ := psk.GeneratePSK(s)
	defer k.Destroy()
	recip, _ := psk.GenerateRecipientKey(s)
	defer recip.Destroy()
	ct, _ := psk.Seal(k, recip.PublicKey(), []byte("psk-1"), pt, aad)

	b.Run("Seal", func(b *testing.B) {
		b.ReportAllocs()
		for b.Loop() {
			if _, err := psk.Seal(k, recip.PublicKey(), []byte("psk-1"), pt, aad); err != nil {
				b.Fatal(err)
			}
		}
	})
	b.Run("Open", func(b *testing.B) {
		b.ReportAllocs()
		for b.Loop() {
			if _, err := psk.Open(k, recip, []byte("psk-1"), ct, aad); err != nil {
				b.Fatal(err)
			}
		}
	})
}
