package secretmem

import "testing"

func TestDoExecutes(t *testing.T) {
	called := false
	Do(func() {
		called = true
	})
	if !called {
		t.Fatal("secretmem.Do did not invoke callback")
	}
	_ = RuntimeSecretActive()
}
