package frodo

import "testing"

func assertZeroBytes(t *testing.T, name string, b []byte) {
	t.Helper()
	for i, v := range b {
		if v != 0 {
			t.Fatalf("%s[%d] = %#x after Destroy", name, i, v)
		}
	}
}

func assertZeroU16(t *testing.T, name string, s []uint16) {
	t.Helper()
	for i, v := range s {
		if v != 0 {
			t.Fatalf("%s[%d] = %#x after Destroy", name, i, v)
		}
	}
}

func TestDestroyZeroesAllSecretFields(t *testing.T) {
	sk, err := GenerateKey(FrodoKEM640SHAKE())
	if err != nil {
		t.Fatalf("GenerateKey: %v", err)
	}
	sk.Destroy()

	sk.mu.RLock()
	defer sk.mu.RUnlock()
	assertZeroBytes(t, "sk.seed", sk.seed[:])
	assertZeroBytes(t, "sk.s", sk.s[:])
	for r := range sk.sT {
		assertZeroU16(t, "sk.sT", sk.sT[r][:])
	}
	assertZeroBytes(t, "sk.raw", sk.raw[:])
	if !sk.destroyed {
		t.Fatal("sk.destroyed = false after Destroy")
	}
}
