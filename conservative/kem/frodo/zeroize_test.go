package frodo

import "testing"

func TestDestroyZeroesAllSecretFields(t *testing.T) {
	sk, err := GenerateKey(FrodoKEM640SHAKE())
	if err != nil {
		t.Fatalf("GenerateKey: %v", err)
	}
	sk.Destroy()
	for i, b := range sk.seed {
		if b != 0 {
			t.Fatalf("sk.seed[%d] = %#x after Destroy", i, b)
		}
	}
	for i, b := range sk.s {
		if b != 0 {
			t.Fatalf("sk.s[%d] = %#x after Destroy", i, b)
		}
	}
	for r := range sk.sT {
		for c, v := range sk.sT[r] {
			if v != 0 {
				t.Fatalf("sk.sT[%d][%d] = %#x after Destroy", r, c, v)
			}
		}
	}
	for i, b := range sk.raw {
		if b != 0 {
			t.Fatalf("sk.raw[%d] = %#x after Destroy", i, b)
		}
	}
	if !sk.destroyed {
		t.Fatal("sk.destroyed = false after Destroy")
	}
}
