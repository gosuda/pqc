package sntrup

import "testing"

func assertSNTRUPZeroBytes(t *testing.T, name string, b []byte) {
	t.Helper()
	for i, v := range b {
		if v != 0 {
			t.Fatalf("%s[%d] = %#x after Destroy", name, i, v)
		}
	}
}

func assertSNTRUPZeroI8(t *testing.T, name string, s []int8) {
	t.Helper()
	for i, v := range s {
		if v != 0 {
			t.Fatalf("%s[%d] = %#x after Destroy", name, i, v)
		}
	}
}

func TestDestroyZeroesAllSecretFields(t *testing.T) {
	sk, err := GenerateKey(SNTRUP761())
	if err != nil {
		t.Fatalf("GenerateKey: %v", err)
	}
	sk.Destroy()

	sk.mu.RLock()
	defer sk.mu.RUnlock()
	assertSNTRUPZeroBytes(t, "sk.seed", sk.seed[:])
	assertSNTRUPZeroI8(t, "sk.f", sk.f[:])
	assertSNTRUPZeroI8(t, "sk.v", sk.v[:])
	assertSNTRUPZeroBytes(t, "sk.rho", sk.rho[:])
	assertSNTRUPZeroBytes(t, "sk.raw", sk.raw[:])
	if !sk.destroyed {
		t.Fatal("sk.destroyed = false after Destroy")
	}
}
