package lms

import (
	"context"
	"testing"

	"gosuda.org/pqc/conservative/sign/stateful/statefultest"
)

func assertLMSZeroBytes(t *testing.T, name string, b []byte) {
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
	_, sk, err := GenerateKey(context.Background(), LMSSHA256M32H5W8(), store, wrapKey)
	if err != nil {
		t.Fatalf("GenerateKey: %v", err)
	}
	sk.Destroy()

	sk.mu.Lock()
	defer sk.mu.Unlock()
	assertLMSZeroBytes(t, "sk.rootSeed", sk.rootSeed[:])
	assertLMSZeroBytes(t, "sk.rootI", sk.rootI[:])
	assertLMSZeroBytes(t, "sk.leaseID", sk.leaseID[:])
	assertLMSZeroBytes(t, "sk.rootTree", sk.rootTree)
	if !sk.destroyed {
		t.Fatal("sk.destroyed = false after Destroy")
	}
}
