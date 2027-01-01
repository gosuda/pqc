package mldsa_test

import (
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
	sk, err := params.ImportSeed(seed[:])
	if err != nil {
		f.Fatalf("ImportSeed: %v", err)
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
	raw, err := sk.PublicKey().ExportRaw()
	if err != nil {
		f.Fatal(err)
	}
	f.Add(raw)
	// Valid signature.
	sig, err := sk.Sign(msg)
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
		_, _ = params.ImportPublicKey(data)
		_, _ = mldsa.MLDSA65().ImportPublicKey(data)
		_, _ = mldsa.MLDSA87().ImportPublicKey(data)
		if k, err := params.ImportExpandedKey(data); err == nil {
			k.Destroy()
		}
		_ = pk.Verify(msg, data)
	})
}
