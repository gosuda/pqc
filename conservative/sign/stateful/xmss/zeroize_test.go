package xmss

import (
	"context"
	"testing"

	"gosuda.org/pqc/conservative/sign/stateful/statefultest"
)

func assertXMSSZeroBytes(t *testing.T, name string, b []byte) {
	t.Helper()
	for i, v := range b {
		if v != 0 {
			t.Fatalf("%s[%d] = %#x after Destroy", name, i, v)
		}
	}
}

func TestDestroyZeroesAllSecretFields(t *testing.T) {
	store := statefultest.NewMemStateStore()
	wrapKey := make([]byte, 32)
	_, sk, err := GenerateKey(context.Background(), XMSSSHA2_10_256(), store, wrapKey)
	if err != nil {
		t.Fatalf("GenerateKey: %v", err)
	}
	sk.Destroy()

	sk.mu.Lock()
	defer sk.mu.Unlock()
	assertXMSSZeroBytes(t, "sk.skSeed", sk.skSeed[:])
	assertXMSSZeroBytes(t, "sk.skPRF", sk.skPRF[:])
	assertXMSSZeroBytes(t, "sk.leaseID", sk.leaseID[:])
	for i := range sk.topTree {
		assertXMSSZeroBytes(t, "sk.topTree", sk.topTree[i][:])
	}
	if !sk.destroyed {
		t.Fatal("sk.destroyed = false after Destroy")
	}
}
