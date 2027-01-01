package slhdsa

import "testing"

func TestDestroyZeroesAllSecretFields(t *testing.T) {
	sk, err := GenerateKey(SLHDSASHAKE_128f())
	if err != nil {
		t.Fatalf("GenerateKey: %v", err)
	}
	sk.Destroy()
	for i := range sk.secret {
		if word := sk.secret[i].Load(); word != 0 {
			t.Fatalf("sk.secret[%d] = %#x after Destroy", i, word)
		}
	}
	if !sk.destroyed.Load() {
		t.Fatal("sk.destroyed = false after Destroy")
	}
}
