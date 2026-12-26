package lms

import (
	"context"
	"testing"

	"gosuda.org/pqc/conservative/sign/stateful/statefultest"
)

func TestDestroyZeroesAllSecretFields(t *testing.T) {
	store := statefultest.NewMemStateStore()
	wrapKey := make([]byte, 32)
	_, sk, err := GenerateKey(context.Background(), LMSSHA256M32H5W8(), store, wrapKey)
	if err != nil {
		t.Fatalf("GenerateKey: %v", err)
	}
	sk.Destroy()
	for i, b := range sk.rootSeed {
		if b != 0 {
			t.Fatalf("sk.rootSeed[%d] = %#x after Destroy", i, b)
		}
	}
	for i, b := range sk.rootI {
		if b != 0 {
			t.Fatalf("sk.rootI[%d] = %#x after Destroy", i, b)
		}
	}
	for i, b := range sk.leaseID {
		if b != 0 {
			t.Fatalf("sk.leaseID[%d] = %#x after Destroy", i, b)
		}
	}
	for i, b := range sk.rootTree {
		if b != 0 {
			t.Fatalf("sk.rootTree[%d] = %#x after Destroy", i, b)
		}
	}
	if !sk.destroyed {
		t.Fatal("sk.destroyed = false after Destroy")
	}
}
