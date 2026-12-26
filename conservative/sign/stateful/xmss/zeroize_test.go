package xmss

import (
	"context"
	"testing"

	"gosuda.org/pqc/conservative/sign/stateful/statefultest"
)

func TestDestroyZeroesAllSecretFields(t *testing.T) {
	store := statefultest.NewMemStateStore()
	wrapKey := make([]byte, 32)
	_, sk, err := GenerateKey(context.Background(), XMSSSHA2_10_256(), store, wrapKey)
	if err != nil {
		t.Fatalf("GenerateKey: %v", err)
	}
	sk.Destroy()
	for i, b := range sk.skSeed {
		if b != 0 || sk.skPRF[i] != 0 {
			t.Fatalf("sk.skSeed/skPRF[%d] non-zero after Destroy", i)
		}
	}
	for i, b := range sk.leaseID {
		if b != 0 {
			t.Fatalf("sk.leaseID[%d] = %#x after Destroy", i, b)
		}
	}
	for i, node := range sk.topTree {
		for j, b := range node {
			if b != 0 {
				t.Fatalf("sk.topTree[%d][%d] = %#x after Destroy", i, j, b)
			}
		}
	}
	if !sk.destroyed {
		t.Fatal("sk.destroyed = false after Destroy")
	}
}
