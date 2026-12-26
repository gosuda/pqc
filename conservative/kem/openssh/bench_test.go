package openssh_test

import (
	"testing"

	"gosuda.org/pqc/conservative/kem/openssh"
)

func BenchmarkOpenSSH(b *testing.B) {
	b.Run("KeyGen", func(b *testing.B) {
		b.ReportAllocs()
		for b.Loop() {
			sk, err := openssh.GenerateKey()
			if err != nil {
				b.Fatal(err)
			}
			sk.Destroy()
		}
	})
	sk, _ := openssh.GenerateKey()
	defer sk.Destroy()
	pk := sk.PublicKey()
	ss := make([]byte, openssh.SharedKeySize)
	ct := make([]byte, openssh.CiphertextSize)
	b.Run("EncapsulateTo", func(b *testing.B) {
		b.ReportAllocs()
		for b.Loop() {
			if err := pk.EncapsulateTo(ss, ct); err != nil {
				b.Fatal(err)
			}
		}
	})
	_ = pk.EncapsulateTo(ss, ct)
	b.Run("DecapsulateTo", func(b *testing.B) {
		b.ReportAllocs()
		for b.Loop() {
			if err := sk.DecapsulateTo(ss, ct); err != nil {
				b.Fatal(err)
			}
		}
	})
}
