package sealbox

import "testing"

func TestDestroyZeroesAllSecretFields(t *testing.T) {
	sk, err := GenerateKey()
	if err != nil {
		t.Fatalf("GenerateKey: %v", err)
	}
	sk.Destroy()
	sk.mu.RLock()
	destroyed := sk.destroyed
	raw := sk.raw
	sk.mu.RUnlock()
	if !destroyed || raw != nil {
		t.Fatalf("PrivateKey not destroyed: destroyed=%v raw=%v", destroyed, raw)
	}

	psk, err := GeneratePSK()
	if err != nil {
		t.Fatalf("GeneratePSK: %v", err)
	}
	psk.mu.RLock()
	backing := psk.raw
	psk.mu.RUnlock()
	psk.Destroy()
	for i, b := range backing {
		if b != 0 {
			t.Fatalf("psk backing[%d] = %#x after Destroy", i, b)
		}
	}
	psk.mu.RLock()
	pskDestroyed := psk.destroyed
	pskRaw := psk.raw
	psk.mu.RUnlock()
	if !pskDestroyed || pskRaw != nil {
		t.Fatalf("PSK not destroyed: destroyed=%v raw=%v", pskDestroyed, pskRaw)
	}
}
