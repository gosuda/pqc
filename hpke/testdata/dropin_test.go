package consumer_test

import (
	"bytes"
	"crypto"
	"crypto/ecdh"
	"crypto/hpke"
	"crypto/mlkem"
	"testing"
)

var (
	_ func(ecdh.Curve) hpke.KEM                                                           = hpke.DHKEM
	_ func(uint16) (hpke.KEM, error)                                                      = hpke.NewKEM
	_ func(uint16) (hpke.KDF, error)                                                      = hpke.NewKDF
	_ func(uint16) (hpke.AEAD, error)                                                     = hpke.NewAEAD
	_ func(*ecdh.PublicKey) (hpke.PublicKey, error)                                       = hpke.NewDHKEMPublicKey
	_ func(ecdh.KeyExchanger) (hpke.PrivateKey, error)                                    = hpke.NewDHKEMPrivateKey
	_ func(crypto.Encapsulator) (hpke.PublicKey, error)                                   = hpke.NewMLKEMPublicKey
	_ func(crypto.Decapsulator) (hpke.PrivateKey, error)                                  = hpke.NewMLKEMPrivateKey
	_ func(crypto.Encapsulator, *ecdh.PublicKey) (hpke.PublicKey, error)                  = hpke.NewHybridPublicKey
	_ func(crypto.Decapsulator, ecdh.KeyExchanger) (hpke.PrivateKey, error)               = hpke.NewHybridPrivateKey
	_ func(hpke.PublicKey, hpke.KDF, hpke.AEAD, []byte) ([]byte, *hpke.Sender, error)     = hpke.NewSender
	_ func([]byte, hpke.PrivateKey, hpke.KDF, hpke.AEAD, []byte) (*hpke.Recipient, error) = hpke.NewRecipient
	_ func(hpke.PublicKey, hpke.KDF, hpke.AEAD, []byte, []byte) ([]byte, error)           = hpke.Seal
	_ func(hpke.PrivateKey, hpke.KDF, hpke.AEAD, []byte, []byte) ([]byte, error)          = hpke.Open
	_ func(hpke.KEM) (hpke.PrivateKey, error)                                             = hpke.KEM.GenerateKey
	_ func(hpke.KEM, []byte) (hpke.PrivateKey, error)                                     = hpke.KEM.DeriveKeyPair
	_ func(hpke.KEM, []byte) (hpke.PrivateKey, error)                                     = hpke.KEM.NewPrivateKey
	_ func(hpke.KEM, []byte) (hpke.PublicKey, error)                                      = hpke.KEM.NewPublicKey
	_ func(hpke.PrivateKey) ([]byte, error)                                               = hpke.PrivateKey.Bytes
	_ func(hpke.PrivateKey) hpke.PublicKey                                                = hpke.PrivateKey.PublicKey
	_ func(hpke.PublicKey) []byte                                                         = hpke.PublicKey.Bytes
	_ func(hpke.PublicKey) hpke.KEM                                                       = hpke.PublicKey.KEM
	_ func(hpke.PrivateKey) hpke.KEM                                                      = hpke.PrivateKey.KEM
)

func TestDropInConsumer(t *testing.T) {
	for _, k := range []hpke.KEM{
		hpke.MLKEM768(), hpke.MLKEM1024(), hpke.MLKEM768P256(), hpke.MLKEM1024P384(), hpke.MLKEM768X25519(),
		hpke.DHKEM(ecdh.P256()), hpke.DHKEM(ecdh.P384()), hpke.DHKEM(ecdh.P521()), hpke.DHKEM(ecdh.X25519()),
	} {
		k, err := hpke.NewKEM(k.ID())
		if err != nil {
			t.Fatal(err)
		}
		pk, sk := roundTripKeys(t, k)
		communicate(t, struct{ hpke.PublicKey }{pk}, struct{ hpke.PrivateKey }{sk})
	}
}

func roundTripKeys(t *testing.T, k hpke.KEM) (hpke.PublicKey, hpke.PrivateKey) {
	t.Helper()
	var sk hpke.PrivateKey
	sk, err := k.GenerateKey()
	if err != nil {
		t.Fatal(err)
	}
	private, err := sk.Bytes()
	if err != nil {
		t.Fatal(err)
	}
	sk, err = k.NewPrivateKey(private)
	clear(private)
	if err != nil {
		t.Fatal(err)
	}
	public := sk.PublicKey().Bytes()
	var pk hpke.PublicKey
	pk, err = k.NewPublicKey(public)
	clear(public)
	if err != nil {
		t.Fatal(err)
	}
	return pk, sk
}

func communicate(t *testing.T, pk hpke.PublicKey, sk hpke.PrivateKey) {
	t.Helper()
	var kdf hpke.KDF = hpke.HKDFSHA256()
	var aead hpke.AEAD = hpke.AES128GCM()
	info, aad, payload := []byte("application"), []byte("header"), []byte("payload")
	enc, sender, err := hpke.NewSender(pk, kdf, aead, info)
	if err != nil {
		t.Fatal(err)
	}
	recipient, err := hpke.NewRecipient(enc, sk, kdf, aead, info)
	if err != nil {
		t.Fatal(err)
	}
	ct, err := sender.Seal(aad, payload)
	if err != nil {
		t.Fatal(err)
	}
	if pt, err := recipient.Open(aad, ct); err != nil || !bytes.Equal(pt, payload) {
		t.Fatalf("Open = %q, %v", pt, err)
	}
}

func TestDropInComponentKeys(t *testing.T) {
	pq, err := mlkem.GenerateKey768()
	if err != nil {
		t.Fatal(err)
	}
	dh, err := ecdh.P256().NewPrivateKey(bytes.Repeat([]byte{1}, 32))
	if err != nil {
		t.Fatal(err)
	}
	for _, pair := range []struct {
		public  func() (hpke.PublicKey, error)
		private func() (hpke.PrivateKey, error)
	}{
		{func() (hpke.PublicKey, error) { return hpke.NewDHKEMPublicKey(dh.PublicKey()) }, func() (hpke.PrivateKey, error) { return hpke.NewDHKEMPrivateKey(dh) }},
		{func() (hpke.PublicKey, error) { return hpke.NewMLKEMPublicKey(pq.Encapsulator()) }, func() (hpke.PrivateKey, error) { return hpke.NewMLKEMPrivateKey(pq) }},
		{func() (hpke.PublicKey, error) { return hpke.NewHybridPublicKey(pq.Encapsulator(), dh.PublicKey()) }, func() (hpke.PrivateKey, error) { return hpke.NewHybridPrivateKey(pq, dh) }},
	} {
		pk, err := pair.public()
		if err != nil {
			t.Fatal(err)
		}
		sk, err := pair.private()
		if err != nil {
			t.Fatal(err)
		}
		communicate(t, pk, sk)
	}
}
