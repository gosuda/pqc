package sntrup_test

import (
	"testing"

	"gosuda.org/pqc/conservative/kem/sntrup"
)

const maxFuzzInput = 65536

func newDeterministicSNTRUPKey(f *testing.F, params sntrup.Parameters) *sntrup.PrivateKey {
	f.Helper()
	var seed [sntrup.SeedSize]byte
	for i := range seed {
		seed[i] = byte(i + 41)
	}
	sk, err := sntrup.NewPrivateKey(params, seed[:])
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
	f.Add(sk.PublicKey().Bytes())
	_, ct := sk.PublicKey().Encapsulate()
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
		_, _ = sntrup.NewPublicKey(params, data)
		_, _ = sntrup.NewPublicKey(sntrup.SNTRUP1013(), data)
		_, _ = sntrup.NewPublicKey(sntrup.SNTRUP1277(), data)
		_, _ = sk.Decapsulate(data)
	})
}
