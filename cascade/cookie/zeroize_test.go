package cookie

import "testing"

func assertZeroKey32(t *testing.T, label string, k [32]byte) {
	t.Helper()
	for i, b := range k {
		if b != 0 {
			t.Fatalf("%s[%d] = %#x after Destroy", label, i, b)
		}
	}
}

func TestCookieGuardDestroyZeroesSecrets(t *testing.T) {
	guard, err := NewCookieGuard()
	if err != nil {
		t.Fatalf("NewCookieGuard: %v", err)
	}
	if err := guard.Rotate(); err != nil {
		t.Fatalf("Rotate: %v", err)
	}
	guard.Destroy()

	guard.mu.Lock()
	defer guard.mu.Unlock()
	if !guard.destroyed || guard.hasPrev {
		t.Fatalf("guard flags not cleared: destroyed=%v hasPrev=%v", guard.destroyed, guard.hasPrev)
	}
	if guard.curBucket != 0 || guard.prevBucket != 0 {
		t.Fatalf("guard buckets not cleared: cur=%d prev=%d", guard.curBucket, guard.prevBucket)
	}
	if guard.curReplay != nil || guard.prevReplay != nil {
		t.Fatal("replay sets not nil after Destroy")
	}
	assertZeroKey32(t, "curKey", guard.curKey)
	assertZeroKey32(t, "prevKey", guard.prevKey)
}
