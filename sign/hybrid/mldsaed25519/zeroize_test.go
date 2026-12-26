package mldsaed25519

import "testing"

func TestDestroyZeroesAllSecretFields(t *testing.T) {
	sk, err := GenerateKey()
	if err != nil {
		t.Fatalf("GenerateKey: %v", err)
	}
	sk.Destroy()
	for i, b := range sk.seed {
		if b != 0 {
			t.Fatalf("sk.seed[%d] = %#x after Destroy", i, b)
		}
	}
	for i, b := range sk.pqSeed {
		if b != 0 {
			t.Fatalf("sk.pqSeed[%d] = %#x after Destroy", i, b)
		}
	}
	for i, b := range sk.ed {
		if b != 0 {
			t.Fatalf("sk.ed[%d] = %#x after Destroy", i, b)
		}
	}
	if sk.pq != nil || !sk.destroyed {
		t.Fatal("sk.pq not cleared or destroyed unset")
	}
}
