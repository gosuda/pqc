package sntrup

import "testing"

func TestDestroyZeroesAllSecretFields(t *testing.T) {
	sk, err := GenerateKey(SNTRUP761())
	if err != nil {
		t.Fatalf("GenerateKey: %v", err)
	}
	sk.Destroy()
	for i, b := range sk.seed {
		if b != 0 {
			t.Fatalf("sk.seed[%d] = %#x after Destroy", i, b)
		}
	}
	for i, v := range sk.f {
		if v != 0 || sk.v[i] != 0 {
			t.Fatalf("sk.f/v[%d] non-zero after Destroy", i)
		}
	}
	for i, b := range sk.rho {
		if b != 0 {
			t.Fatalf("sk.rho[%d] = %#x after Destroy", i, b)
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
