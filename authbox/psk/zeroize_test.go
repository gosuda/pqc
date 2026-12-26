package psk

import "testing"

func TestDestroyZeroesAllSecretFields(t *testing.T) {
	k, err := GeneratePSK(SuiteX448MLKEM1024AEGIS256())
	if err != nil {
		t.Fatalf("GeneratePSK: %v", err)
	}
	k.Destroy()
	k.mu.RLock()
	defer k.mu.RUnlock()
	for i, b := range k.raw {
		if b != 0 {
			t.Fatalf("k.raw[%d] = %#x after Destroy", i, b)
		}
	}
	if !k.destroyed {
		t.Fatal("k.destroyed = false after Destroy")
	}
}
