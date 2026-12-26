package secretbox

import "testing"

func TestDestroyZeroesAllSecretFields(t *testing.T) {
	k, err := GenerateKey(SuiteAEGIS256CMT())
	if err != nil {
		t.Fatalf("GenerateKey: %v", err)
	}
	k.Destroy()
	k.mu.RLock()
	for i, b := range k.raw {
		if b != 0 {
			k.mu.RUnlock()
			t.Fatalf("k.raw[%d] = %#x after Destroy", i, b)
		}
	}
	kDestroyed := k.destroyed
	k.mu.RUnlock()
	if !kDestroyed {
		t.Fatal("k.destroyed = false after Destroy")
	}

	dk, err := GenerateDeterministicKey()
	if err != nil {
		t.Fatalf("GenerateDeterministicKey: %v", err)
	}
	dk.Destroy()
	dk.mu.RLock()
	for i, b := range dk.raw {
		if b != 0 {
			dk.mu.RUnlock()
			t.Fatalf("dk.raw[%d] = %#x after Destroy", i, b)
		}
	}
	dkDestroyed := dk.destroyed
	dk.mu.RUnlock()
	if !dkDestroyed {
		t.Fatal("dk.destroyed = false after Destroy")
	}
}
