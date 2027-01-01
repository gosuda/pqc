package sntrup_test

import (
	"testing"

	"gosuda.org/pqc/kem/sntrup"
)

const maxFuzzInput = 65536

func newDeterministicSNTRUPKey(f *testing.F, params sntrup.Parameters) *sntrup.PrivateKey {
	f.Helper()
	var seed [sntrup.SeedSize]byte
	for i := range seed {
		seed[i] = byte(i + 41)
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

func seedSNTRUPCorpus(f *testing.F, params sntrup.Parameters, sk *sntrup.PrivateKey) {
	f.Helper()
	f.Add([]byte(nil))
	f.Add([]byte{})
	// Truncated key / ciphertext.
	f.Add(filledBytes(32, 0xab))
	// Non-canonical all-0xFF public key.
	f.Add(filledBytes(params.PublicKeySize(), 0xff))
	// All-0xFF ciphertext triggering constant-time implicit rejection.
	f.Add(filledBytes(params.CiphertextSize(), 0xff))
	// Valid public key and ciphertext.
	raw, err := sk.PublicKey().ExportRaw()
	if err != nil {
		f.Fatal(err)
	}
	f.Add(raw)
	_, ct, err := sk.PublicKey().Encapsulate()
	if err != nil {
		f.Fatal(err)
	}
	f.Add(ct)
}

func FuzzSNTRUPDecoders(f *testing.F) {
	params := sntrup.SNTRUP761()
	sk := newDeterministicSNTRUPKey(f, params)
	defer sk.Destroy()
	seedSNTRUPCorpus(f, params, sk)

	f.Fuzz(func(t *testing.T, data []byte) {
		if len(data) > maxFuzzInput {
			return
		}
		_, _ = params.ImportPublicKey(data)
		_, _ = sntrup.SNTRUP1013().ImportPublicKey(data)
		_, _ = sntrup.SNTRUP1277().ImportPublicKey(data)
		_, _ = sk.Decapsulate(data)
	})
}
