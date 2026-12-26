package lms_test

import (
	"context"
	"testing"

	"gosuda.org/pqc/conservative/sign/stateful/lms"
	"gosuda.org/pqc/conservative/sign/stateful/statefultest"
)

func BenchmarkLMSVerify(b *testing.B) {
	store := statefultest.NewMemStateStore()
	wrapKey := make([]byte, 32)
	_, sk, err := lms.GenerateKey(context.Background(), lms.LMSSHA256M32H5W8(), store, wrapKey)
	if err != nil {
		b.Fatal(err)
	}
	defer sk.Destroy()
	msg := []byte("lms-bench-msg")
	sig, err := sk.SignContext(context.Background(), msg)
	if err != nil {
		b.Fatal(err)
	}
	pk := sk.PublicKey()

	b.ReportAllocs()
	b.ResetTimer()
	for b.Loop() {
		if err := lms.Verify(pk, msg, sig); err != nil {
			b.Fatal(err)
		}
	}
}
