package mlkem

import (
	"crypto/fips140"
	"errors"
	"testing"

	"gosuda.org/pqc"
)

func assertZeroSlice(t *testing.T, label string, b []byte) {
	t.Helper()
	for i, v := range b {
		if v != 0 {
			t.Fatalf("%s[%d] = %#x after Destroy", label, i, v)
		}
	}
}

func verifyMLKEMZeroize(t *testing.T, params Parameters) {
	t.Helper()
	sk, err := GenerateKey(params)
	if err != nil {
		t.Fatalf("%s GenerateKey: %v", params, err)
	}
	sk.mu.RLock()
	dk := sk.dk
	sk.mu.RUnlock()
	sk.Destroy()
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	assertZeroSlice(t, params.String()+" sk.seed", sk.seed[:])
	assertZeroSlice(t, params.String()+" sk.dk", dk)
	if sk.dk != nil || sk.std768 != nil || sk.std1k != nil || !sk.destroyed {
		t.Fatalf("%s std handles not cleared or destroyed flag unset", params)
	}
}

func TestDestroyZeroesAllSecretFields(t *testing.T) {
	for _, params := range []Parameters{MLKEM512(), MLKEM768(), MLKEM1024()} {
		if params == MLKEM512() && fips140.Enforced() {
			if sk, err := GenerateKey(params); sk != nil || !errors.Is(err, pqc.ErrPolicyViolation) {
				t.Fatalf("strict local key creation: %v", err)
			}
			continue
		}
		verifyMLKEMZeroize(t, params)
	}
}
