package xwing

import "testing"

func TestDestroyZeroesAllSecretFields(t *testing.T) {
	sk, err := GenerateKey()
	if err != nil {
		t.Fatalf("GenerateKey: %v", err)
	}
	sk.Destroy()
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	for i, b := range sk.seed {
		if b != 0 {
			t.Fatalf("sk.seed[%d] = %#x after Destroy", i, b)
		}
	}
	if sk.pq != nil || sk.x != nil || !sk.destroyed {
		t.Fatal("component private keys not cleared or destroyed flag unset")
	}
}
