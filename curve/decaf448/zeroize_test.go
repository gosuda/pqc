package decaf448

import "testing"

func TestDestroyZeroesAllSecretFields(t *testing.T) {
	sc, err := GenerateScalar()
	if err != nil {
		t.Fatalf("GenerateScalar: %v", err)
	}
	sc.Destroy()
	sc.mu.RLock()
	defer sc.mu.RUnlock()
	for i, limb := range sc.val {
		if limb != 0 {
			t.Fatalf("sc.val[%d] = %#x after Destroy, want 0", i, limb)
		}
	}
	if !sc.destroyed {
		t.Fatal("sc.destroyed = false after Destroy")
	}
}
