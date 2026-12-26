package mldsa

import "testing"

func TestDestroyZeroesAllSecretFields(t *testing.T) {
	for _, params := range []Parameters{MLDSA44(), MLDSA65(), MLDSA87()} {
		sk, err := GenerateKey(params)
		if err != nil {
			t.Fatalf("%s GenerateKey: %v", params, err)
		}
		sk.Destroy()
		for i, b := range sk.seed {
			if b != 0 {
				t.Fatalf("%s sk.seed[%d] = %#x after Destroy", params, i, b)
			}
		}
		for i, b := range sk.skRaw {
			if b != 0 {
				t.Fatalf("%s sk.skRaw[%d] = %#x after Destroy", params, i, b)
			}
		}
		for i, b := range sk.expanded.key {
			if b != 0 {
				t.Fatalf("%s sk.expanded.key[%d] = %#x after Destroy", params, i, b)
			}
		}
		for i, b := range sk.expanded.rho {
			if b != 0 {
				t.Fatalf("%s sk.expanded.rho[%d] = %#x after Destroy", params, i, b)
			}
		}
		if sk.std.usesStdlib() || !sk.destroyed {
			t.Fatalf("%s std backend not released or destroyed unset", params)
		}
	}
}
