package hpke_test

import (
	"testing"

	"gosuda.org/pqc/hpke"
)

const maxFuzzInput = 65536

func newDeterministicHPKEKey(f *testing.F, kem hpke.KEM) *hpke.PrivateKey {
	f.Helper()
	ikm := make([]byte, kem.PrivateKeySize())
	for i := range ikm {
		ikm[i] = byte(i + 23)
	}
	sk, err := kem.DeriveKeyPair(ikm)
	if err != nil {
		f.Fatalf("DeriveKeyPair: %v", err)
	}
	return sk
}

type hpkeFuzzEnv struct {
	kem  hpke.KEM
	kdf  hpke.KDF
	aead hpke.AEAD
	info []byte
	sk   *hpke.PrivateKey
}

func seedHPKECorpus(f *testing.F, env hpkeFuzzEnv) {
	f.Helper()
	f.Add([]byte(nil))
	f.Add([]byte{})
	// Truncated enc.
	f.Add(make([]byte, 16))
	// Exact enc size with all-0xFF bytes and no ciphertext.
	badEnc := make([]byte, env.kem.EncSize())
	for i := range badEnc {
		badEnc[i] = 0xff
	}
	f.Add(badEnc)
	// Oversized garbage input.
	f.Add(make([]byte, env.kem.EncSize()+256))

	ct, err := hpke.Seal(env.sk.PublicKey(), env.kdf, env.aead, env.info, []byte("hpke-fuzz-seed"))
	if err != nil {
		f.Fatalf("Seal: %v", err)
	}
	f.Add(ct)
	corrupted := append([]byte(nil), ct...)
	corrupted[0] ^= 0x01
	f.Add(corrupted)
}

func FuzzHPKERecipientOpen(f *testing.F) {
	kem := hpke.MLKEM768()
	sk := newDeterministicHPKEKey(f, kem)
	defer sk.Destroy()
	env := hpkeFuzzEnv{
		kem:  kem,
		kdf:  hpke.HKDFSHA256(),
		aead: hpke.AES256GCM(),
		info: []byte("hpke-fuzz-info"),
		sk:   sk,
	}
	seedHPKECorpus(f, env)

	encSize := kem.EncSize()
	f.Fuzz(func(t *testing.T, data []byte) {
		if len(data) > maxFuzzInput {
			return
		}
		_, _ = hpke.Open(env.sk, env.kdf, env.aead, env.info, data)
		_, _ = env.kem.NewPublicKey(data)
		if k, err := env.kem.NewPrivateKey(data); err == nil {
			k.Destroy()
		}
		if r, err := hpke.NewRecipient(data, env.sk, env.kdf, env.aead, env.info); err == nil {
			_, _ = r.Open(nil, data)
			r.Destroy()
		}
		if len(data) >= encSize {
			if r, err := hpke.NewRecipient(data[:encSize], env.sk, env.kdf, env.aead, env.info); err == nil {
				_, _ = r.Open(nil, data[encSize:])
				r.Destroy()
			}
		}
	})
}
