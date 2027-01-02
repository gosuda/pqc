package mldsaed448

import "testing"

func assertZeroSlice(t *testing.T, name string, b []byte) {
	t.Helper()
	for i, v := range b {
		if v != 0 {
			t.Fatalf("%s[%d] = %#x after Destroy", name, i, v)
		}
	}
}

func TestDestroyZeroesAllSecretFields(t *testing.T) {
	sk, err := GenerateKey()
	if err != nil {
		t.Fatalf("GenerateKey: %v", err)
	}
	sk.Destroy()
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	assertZeroSlice(t, "sk.seed", sk.seed[:])
	assertZeroSlice(t, "sk.pqSeed", sk.pqSeed[:])
	assertZeroSlice(t, "sk.edSeed", sk.edSeed[:])
	if sk.pq != nil || sk.ed != nil || !sk.destroyed {
		t.Fatal("component keys not cleared or destroyed unset")
	}
}
