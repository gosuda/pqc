package authbox_test

import (
	"testing"

	"gosuda.org/pqc/authbox"
)

func BenchmarkAuthBox(b *testing.B) {
	pt := make([]byte, 1024)
	aad := []byte("authbox-bench")
	s := authbox.SuiteMLDSA87Ed448X448MLKEM1024()
	sender, _ := authbox.GenerateSigningKey(s)
	defer sender.Destroy()
	recip, _ := authbox.GenerateRecipientKey(s)
	defer recip.Destroy()
	ct, _ := authbox.Seal(sender, recip.PublicKey(), pt, aad)

	b.Run("Seal", func(b *testing.B) {
		b.ReportAllocs()
		for b.Loop() {
			if _, err := authbox.Seal(sender, recip.PublicKey(), pt, aad); err != nil {
				b.Fatal(err)
			}
		}
	})
	b.Run("Open", func(b *testing.B) {
		b.ReportAllocs()
		for b.Loop() {
			if _, err := authbox.Open(sender.VerifyKey(), recip, ct, aad); err != nil {
				b.Fatal(err)
			}
		}
	})
}
