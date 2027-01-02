package ed448

import "testing"

func TestDestroyZeroesAllSecretFields(t *testing.T) {
	sk, err := GenerateKey()
	if err != nil {
		t.Fatalf("GenerateKey: %v", err)
	}
	sk.Destroy()
	for i := range sk.words {
		if word := sk.words[i].Load(); word != 0 {
			t.Fatalf("sk.words[%d] = %#x after Destroy, want 0", i, word)
		}
	}
	if !sk.destroyed.Load() {
		t.Fatal("sk.destroyed = false after Destroy")
	}
}
