package mlkemecdh_test

import (
	"testing"

	"gosuda.org/pqc/kem/hybrid/mlkemecdh"
)

func BenchmarkMLKEMECDH(b *testing.B) {
	for _, params := range []mlkemecdh.Parameters{mlkemecdh.MLKEM768P256(), mlkemecdh.MLKEM1024P384()} {
		b.Run(params.String()+"/KeyGen", func(b *testing.B) {
			b.ReportAllocs()
			for b.Loop() {
				sk, err := mlkemecdh.GenerateKey(params)
				if err != nil {
					b.Fatal(err)
				}
				sk.Destroy()
			}
		})
		sk, _ := mlkemecdh.GenerateKey(params)
		pk := sk.PublicKey()
		ss := make([]byte, mlkemecdh.SharedKeySize)
		ct := make([]byte, params.CiphertextSize())
		b.Run(params.String()+"/EncapsulateTo", func(b *testing.B) {
			b.ReportAllocs()
			for b.Loop() {
				if err := pk.EncapsulateTo(ss, ct); err != nil {
					b.Fatal(err)
				}
			}
		})
		_ = pk.EncapsulateTo(ss, ct)
		b.Run(params.String()+"/DecapsulateTo", func(b *testing.B) {
			b.ReportAllocs()
			for b.Loop() {
				if err := sk.DecapsulateTo(ss, ct); err != nil {
					b.Fatal(err)
				}
			}
		})
		sk.Destroy()
	}
}
