package hpke

import (
	"errors"
	"testing"

	"gosuda.org/pqc"
)

func assertZeroSlice(t *testing.T, name string, b []byte) {
	t.Helper()
	for i, v := range b {
		if v != 0 {
			t.Fatalf("%s[%d] = %#x after Destroy", name, i, v)
		}
	}
}

func verifyPSKDestroyZeroize(t *testing.T) {
	t.Helper()
	rawPSK := make([]byte, 32)
	for i := range rawPSK {
		rawPSK[i] = byte(i + 1)
	}
	psk := PSK{Key: rawPSK, ID: []byte("psk-id")}
	psk.Destroy()
	assertZeroSlice(t, "rawPSK", rawPSK)
	if psk.Key != nil || psk.ID != nil {
		t.Fatal("PSK fields not nilled after Destroy")
	}
}

func TestDestroyZeroesAllSecretFields(t *testing.T) {
	verifyPSKDestroyZeroize(t)

	key, err := MLKEM768().GenerateKey()
	if err != nil {
		t.Fatalf("GenerateKey: %v", err)
	}
	sk := key.(*privateKey)
	_, sender, err := NewSender(sk.PublicKey(), HKDFSHA256(), AES256GCM(), []byte("info"))
	if err != nil {
		t.Fatalf("NewSender: %v", err)
	}
	sender.ctx.mu.Lock()
	expRef := sender.ctx.exporterSecret
	sender.ctx.mu.Unlock()

	sender.Destroy()
	sender.ctx.mu.Lock()
	assertZeroSlice(t, "baseNonce", sender.ctx.baseNonce[:])
	assertZeroSlice(t, "nonceBuf", sender.ctx.nonceBuf[:])
	sender.ctx.mu.Unlock()
	assertZeroSlice(t, "exporterSecret", expRef)

	sk.mu.RLock()
	native := sk.dec.native
	sk.mu.RUnlock()
	sk.Destroy()
	if b, err := native.ExportSeed(); b != nil || !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("underlying native private key survived Destroy: %v", err)
	}
	sk.mu.RLock()
	destroyed := sk.destroyed
	dec := sk.dec
	sk.mu.RUnlock()
	if !destroyed || dec != nil {
		t.Fatal("hpke.PrivateKey not destroyed")
	}
}
