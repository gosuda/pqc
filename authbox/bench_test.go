package authbox_test

import (
	"testing"

	"gosuda.org/pqc/authbox"
)

func BenchmarkAuthBox(b *testing.B) {
	pt := make([]byte, 1024)
	aad := []byte("authbox-bench")
	for _, s := range []authbox.Suite{authbox.Default(), authbox.NIST()} {
		sender, _ := s.GenerateSigningKey()
		recip, _ := s.GenerateRecipientKey()
		ct, _ := sender.SealTo(recip.PublicKey(), pt, aad)

		b.Run(s.Name()+"/SealTo", func(b *testing.B) {
			b.ReportAllocs()
			for b.Loop() {
				if _, err := sender.SealTo(recip.PublicKey(), pt, aad); err != nil {
					b.Fatal(err)
				}
			}
		})
		b.Run(s.Name()+"/OpenFrom", func(b *testing.B) {
			b.ReportAllocs()
			for b.Loop() {
				if _, err := recip.OpenFrom(sender.VerifyKey(), ct, aad); err != nil {
					b.Fatal(err)
				}
			}
		})
		sender.Destroy()
		recip.Destroy()
	}
}
