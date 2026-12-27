package hqc_test

import (
	"testing"

	"gosuda.org/pqc/conservative/kem/hqc"
)

const maxFuzzInput = 65536

func newDeterministicHQCKey(f *testing.F, params hqc.Parameters) *hqc.PrivateKey {
	f.Helper()
	var seed [hqc.SeedSize]byte
	for i := range seed {
		seed[i] = byte(i + 43)
	}
	sk, err := hqc.NewPrivateKey(params, seed[:])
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

func seedHQCCorpus(f *testing.F, params hqc.Parameters, sk *hqc.PrivateKey) {
	f.Helper()
	f.Add([]byte(nil))
	f.Add([]byte{})
	// Truncated key / ciphertext.
	f.Add(filledBytes(32, 0xcd))
	// Non-canonical all-0xFF public key (non-zero unused high bits in tail byte).
	f.Add(filledBytes(params.PublicKeySize(), 0xff))
	// All-0xFF ciphertext triggering constant-time implicit rejection.
	f.Add(filledBytes(params.CiphertextSize(), 0xff))
	// Valid public key and ciphertext.
	f.Add(sk.PublicKey().Bytes())
	_, ct := sk.PublicKey().Encapsulate()
	f.Add(ct)
}

func FuzzHQCDecoders(f *testing.F) {
	params := hqc.HQC1()
	sk := newDeterministicHQCKey(f, params)
	defer sk.Destroy()
	seedHQCCorpus(f, params, sk)

	f.Fuzz(func(t *testing.T, data []byte) {
		if len(data) > maxFuzzInput {
			return
		}
		_, _ = hqc.NewPublicKey(params, data)
		_, _ = hqc.NewPublicKey(hqc.HQC3(), data)
		_, _ = hqc.NewPublicKey(hqc.HQC5(), data)
		_, _ = sk.Decapsulate(data)
	})
}
