package decaf448

import "testing"

func TestDestroyZeroesAllSecretFields(t *testing.T) {
	sc, err := GenerateScalar()
	if err != nil {
		t.Fatalf("GenerateScalar: %v", err)
	}
	sc.Destroy()
	for i := range sc.words {
		if word := sc.words[i].Load(); word != 0 {
			t.Fatalf("sc.words[%d] = %#x after Destroy, want 0", i, word)
		}
	}
	if !sc.destroyed.Load() {
		t.Fatal("sc.destroyed = false after Destroy")
	}
}
