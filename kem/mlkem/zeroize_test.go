package mlkem

import "testing"

func TestDestroyZeroesAllSecretFields(t *testing.T) {
	for _, params := range []Parameters{MLKEM512(), MLKEM768(), MLKEM1024()} {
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
		for i, b := range sk.dk {
			if b != 0 {
				t.Fatalf("%s sk.dk[%d] = %#x after Destroy", params, i, b)
			}
		}
		if sk.std768 != nil || sk.std1k != nil || !sk.destroyed {
			t.Fatalf("%s std handles not cleared or destroyed flag unset", params)
		}
	}
}
