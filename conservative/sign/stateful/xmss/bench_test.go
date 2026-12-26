package xmss_test

import (
	"context"
	"testing"

	"gosuda.org/pqc/conservative/sign/stateful/statefultest"
	"gosuda.org/pqc/conservative/sign/stateful/xmss"
)

func BenchmarkXMSSVerify(b *testing.B) {
	store := statefultest.NewMemStateStore()
	wrapKey := make([]byte, 32)
	_, sk, err := xmss.GenerateKey(context.Background(), xmss.XMSSSHA2_10_256(), store, wrapKey)
	if err != nil {
		b.Fatal(err)
	}
	defer sk.Destroy()
	msg := []byte("xmss-bench-msg")
	sig, err := sk.SignContext(context.Background(), msg)
	if err != nil {
		b.Fatal(err)
	}
	pk := sk.PublicKey()

	b.ReportAllocs()
	b.ResetTimer()
	for b.Loop() {
		if err := xmss.Verify(pk, msg, sig); err != nil {
			b.Fatal(err)
		}
	}
}
