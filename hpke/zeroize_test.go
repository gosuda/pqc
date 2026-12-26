package hpke

import "testing"

func TestDestroyZeroesAllSecretFields(t *testing.T) {
	rawPSK := make([]byte, 32)
	for i := range rawPSK {
		rawPSK[i] = byte(i + 1)
	}
	psk := PSK{Key: rawPSK, ID: []byte("psk-id")}
	psk.Destroy()
	for i, b := range rawPSK {
		if b != 0 {
			t.Fatalf("rawPSK[%d] = %#x after Destroy", i, b)
		}
	}
	if psk.Key != nil || psk.ID != nil {
		t.Fatal("PSK fields not nilled after Destroy")
	}

	sk, err := MLKEM768().GenerateKey()
	if err != nil {
		t.Fatalf("GenerateKey: %v", err)
	}
	_, sender, err := NewSender(sk.PublicKey(), HKDFSHA256(), AES256GCM(), []byte("info"))
	if err != nil {
		t.Fatalf("NewSender: %v", err)
	}
	expRef := sender.ctx.exporterSecret
	sender.Destroy()
	for i, b := range sender.ctx.baseNonce {
		if b != 0 {
			t.Fatalf("baseNonce[%d] = %#x after Destroy", i, b)
		}
	}
	for i, b := range sender.ctx.nonceBuf {
		if b != 0 {
			t.Fatalf("nonceBuf[%d] = %#x after Destroy", i, b)
		}
	}
	for i, b := range expRef {
		if b != 0 {
			t.Fatalf("exporterSecret[%d] = %#x after Destroy", i, b)
		}
	}
	sk.Destroy()
	if !sk.destroyed || sk.dec != nil {
		t.Fatal("hpke.PrivateKey not destroyed")
	}
}
