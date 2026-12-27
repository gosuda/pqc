package mldsa_test

import (
	"crypto/rand"
	"testing"

	"gosuda.org/pqc/sign/mldsa"
)

const maxFuzzInput = 65536

func newDeterministicMLDSAKey(f *testing.F, params mldsa.Parameters) *mldsa.PrivateKey {
	f.Helper()
	var seed [mldsa.SeedSize]byte
	for i := range seed {
		seed[i] = byte(i + 37)
	}
	sk, err := mldsa.NewPrivateKey(params, seed[:])
	if err != nil {
		f.Fatalf("NewPrivateKey: %v", err)
	}
	return sk
}

func filledBytes(n int, v byte) []byte {
	out := make([]byte, n)
	for i := range out {
		out[i] = v
	}
	return out
}

func seedMLDSACorpus(f *testing.F, params mldsa.Parameters, sk *mldsa.PrivateKey, msg []byte) {
	f.Helper()
	f.Add([]byte(nil))
	f.Add([]byte{})
	// Truncated public key / signature.
	f.Add(filledBytes(64, 0x55))
	// All-0xFF signature of exact length (triggers strict hint and norm rejection).
	f.Add(filledBytes(params.SignatureSize(), 0xff))
	// All-0x00 signature of exact length.
	f.Add(filledBytes(params.SignatureSize(), 0x00))
	// Valid public key.
	f.Add(sk.PublicKey().Bytes())
	// Valid signature.
	sig, err := sk.Sign(rand.Reader, msg, nil)
	if err != nil {
		f.Fatalf("Sign: %v", err)
	}
	f.Add(sig)
}

func FuzzMLDSADecoders(f *testing.F) {
	params := mldsa.MLDSA44()
	sk := newDeterministicMLDSAKey(f, params)
	defer sk.Destroy()
	pk := sk.PublicKey()
	msg := []byte("mldsa-fuzz-message")
	seedMLDSACorpus(f, params, sk, msg)

	f.Fuzz(func(t *testing.T, data []byte) {
		if len(data) > maxFuzzInput {
			return
		}
		_, _ = mldsa.NewPublicKey(params, data)
		_, _ = mldsa.NewPublicKey(mldsa.MLDSA65(), data)
		_, _ = mldsa.NewPublicKey(mldsa.MLDSA87(), data)
		if k, err := mldsa.NewPrivateKeyFromExpanded(params, data); err == nil {
			k.Destroy()
		}
		_ = mldsa.Verify(pk, msg, data, nil)
	})
}
