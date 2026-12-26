package secretbox

import "testing"

func TestDestroyZeroesAllSecretFields(t *testing.T) {
	k, err := GenerateKey(SuiteAEGIS256CMT())
	if err != nil {
		t.Fatalf("GenerateKey: %v", err)
	}
	k.Destroy()
	for i, b := range k.raw {
		if b != 0 {
			t.Fatalf("k.raw[%d] = %#x after Destroy", i, b)
		}
	}
	if !k.destroyed {
		t.Fatal("k.destroyed = false after Destroy")
	}

	dk, err := GenerateDeterministicKey()
	if err != nil {
		t.Fatalf("GenerateDeterministicKey: %v", err)
	}
	dk.Destroy()
	for i, b := range dk.raw {
		if b != 0 {
			t.Fatalf("dk.raw[%d] = %#x after Destroy", i, b)
		}
	}
	if !dk.destroyed {
		t.Fatal("dk.destroyed = false after Destroy")
	}
}
