package hqc

import "testing"

func assertHQCZeroBytes(t *testing.T, params Parameters, name string, b []byte) {
	t.Helper()
	for i, v := range b {
		if v != 0 {
			t.Fatalf("%s %s[%d] = %#x after Destroy", params, name, i, v)
		}
	}
}

func assertHQCZeroU64(t *testing.T, params Parameters, name string, s []uint64) {
	t.Helper()
	for i, v := range s {
		if v != 0 {
			t.Fatalf("%s %s[%d] = %#x after Destroy", params, name, i, v)
		}
	}
}

func TestDestroyZeroesAllSecretFields(t *testing.T) {
	for _, params := range []Parameters{HQC1(), HQC3(), HQC5()} {
		sk, err := GenerateKey(params)
		if err != nil {
			t.Fatalf("%s GenerateKey: %v", params, err)
		}
		sk.Destroy()

		sk.mu.RLock()
		assertHQCZeroBytes(t, params, "sk.seed", sk.seed[:])
		assertHQCZeroBytes(t, params, "sk.seedDK", sk.seedDK[:])
		assertHQCZeroBytes(t, params, "sk.sigma", sk.sigma[:])
		assertHQCZeroU64(t, params, "sk.y", sk.y[:])
		destroyed := sk.destroyed
		sk.mu.RUnlock()
		if !destroyed {
			t.Fatalf("%s sk.destroyed = false after Destroy", params)
		}
	}
}
