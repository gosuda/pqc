package mldsa

import "testing"

func assertZeroSlice(t *testing.T, label string, b []byte) {
	t.Helper()
	for i, v := range b {
		if v != 0 {
			t.Fatalf("%s[%d] = %#x after Destroy", label, i, v)
		}
	}
}

func verifyMLDSAZeroize(t *testing.T, params Parameters) {
	t.Helper()
	sk, err := GenerateKey(params)
	if err != nil {
		t.Fatalf("%s GenerateKey: %v", params, err)
	}
	sk.mu.RLock()
	local := sk.local
	sk.mu.RUnlock()
	sk.Destroy()
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	assertZeroSlice(t, params.String()+" sk.seed", sk.seed[:])
	if local != nil {
		assertZeroSlice(t, params.String()+" local.raw", local.raw[:])
		assertZeroSlice(t, params.String()+" local.expanded.key", local.expanded.key[:])
		assertZeroSlice(t, params.String()+" local.expanded.rho", local.expanded.rho[:])
	}
	if sk.local != nil || sk.std.usesStdlib() || !sk.destroyed {
		t.Fatalf("%s std backend not released or destroyed unset", params)
	}
}

func TestDestroyZeroesAllSecretFields(t *testing.T) {
	for _, params := range []Parameters{MLDSA44(), MLDSA65(), MLDSA87()} {
		verifyMLDSAZeroize(t, params)
	}
}
