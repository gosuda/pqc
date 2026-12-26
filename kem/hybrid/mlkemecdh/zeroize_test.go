package mlkemecdh

import "testing"

func TestDestroyZeroesAllSecretFields(t *testing.T) {
	for _, params := range []Parameters{MLKEM768P256(), MLKEM1024P384()} {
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
		if sk.pq != nil || sk.t != nil || !sk.destroyed {
			t.Fatalf("%s component private keys not cleared", params)
		}
	}
}
