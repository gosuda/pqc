package mceliece_test

import (
	"testing"

	"gosuda.org/pqc/conservative/kem/mceliece"
)

func BenchmarkMcEliece348864f(b *testing.B) {
	params := mceliece.McEliece348864f()
	ws, err := mceliece.NewWorkspace(params)
	if err != nil {
		b.Fatal(err)
	}
	defer ws.Destroy()
	sk, err := mceliece.GenerateKeyWithWorkspace(ws)
	if err != nil {
		b.Fatal(err)
	}
	defer sk.Destroy()
	pk := sk.PublicKey()
	ss := make([]byte, mceliece.SharedKeySize)
	ct := make([]byte, params.CiphertextSize())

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
