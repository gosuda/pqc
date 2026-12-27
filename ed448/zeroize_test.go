package ed448

import "testing"

func TestDestroyZeroesAllSecretFields(t *testing.T) {
	sk, err := GenerateKey()
	if err != nil {
		t.Fatalf("GenerateKey: %v", err)
	}
	sk.Destroy()
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	for i, b := range sk.raw {
		if b != 0 {
			t.Fatalf("sk.raw[%d] = %#x after Destroy, want 0", i, b)
		}
	}
	if !sk.destroyed {
		t.Fatal("sk.destroyed = false after Destroy")
	}
}
