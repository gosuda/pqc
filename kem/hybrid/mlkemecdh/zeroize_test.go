package mlkemecdh

import "testing"

func verifyMLKEMECDHZeroize(t *testing.T, params Parameters) {
	t.Helper()
	sk, err := GenerateKey(params)
	if err != nil {
		t.Fatalf("%s GenerateKey: %v", params, err)
	}
	sk.Destroy()
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	for i, b := range sk.seed {
		if b != 0 {
			t.Fatalf("%s sk.seed[%d] = %#x after Destroy", params, i, b)
		}
	}
	if sk.pq != nil || sk.t != nil || !sk.destroyed {
		t.Fatalf("%s component private keys not cleared", params)
	}
}

func TestDestroyZeroesAllSecretFields(t *testing.T) {
	for _, params := range []Parameters{MLKEM768P256(), MLKEM1024P384()} {
		verifyMLKEMECDHZeroize(t, params)
	}
}
