package hqc

import "testing"

func TestDestroyZeroesAllSecretFields(t *testing.T) {
	for _, params := range []Parameters{HQC1(), HQC3(), HQC5()} {
		sk, err := GenerateKey(params)
		if err != nil {
			t.Fatalf("%s GenerateKey: %v", params, err)
		}
		sk.Destroy()
		for i, b := range sk.seed {
			if b != 0 || sk.seedDK[i] != 0 {
				t.Fatalf("%s sk.seed/seedDK[%d] non-zero after Destroy", params, i)
			}
		}
		for i, b := range sk.sigma {
			if b != 0 {
				t.Fatalf("%s sk.sigma[%d] = %#x after Destroy", params, i, b)
			}
		}
		for i, w := range sk.y {
			if w != 0 {
				t.Fatalf("%s sk.y[%d] = %#x after Destroy", params, i, w)
			}
		}
		if !sk.destroyed {
			t.Fatalf("%s sk.destroyed = false after Destroy", params)
		}
	}
}
