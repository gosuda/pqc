package authbox_test

import (
	"testing"

	"gosuda.org/pqc/authbox"
)

func BenchmarkAuthBox(b *testing.B) {
	pt := make([]byte, 1024)
	aad := []byte("authbox-bench")
	for _, s := range []authbox.Suite{authbox.Default(), authbox.NIST()} {
		sender, err := s.GenerateSigningKey()
		if err != nil {
			b.Fatal(err)
		}
		b.Cleanup(sender.Destroy)
		recip, err := s.GenerateRecipientKey()
		if err != nil {
			b.Fatal(err)
		}
		b.Cleanup(recip.Destroy)
		ct, err := sender.SealTo(recip.PublicKey(), pt, aad)
		if err != nil {
			b.Fatal(err)
		}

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
	}
}
