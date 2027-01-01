package hqc_test

import (
	"testing"

	"gosuda.org/pqc/kem/hqc"
)

const maxFuzzInput = 65536

func newDeterministicHQCKey(f *testing.F, params hqc.Parameters) *hqc.PrivateKey {
	f.Helper()
	var seed [hqc.SeedSize]byte
	for i := range seed {
		seed[i] = byte(i + 43)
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

func FuzzHQCDecoders(f *testing.F) {
	params := hqc.HQC1()
	sk := newDeterministicHQCKey(f, params)
	defer sk.Destroy()
	seedHQCCorpus(f, params, sk)

	f.Fuzz(func(t *testing.T, data []byte) {
		if len(data) > maxFuzzInput {
			return
		}
		_, _ = params.ImportPublicKey(data)
		_, _ = hqc.HQC3().ImportPublicKey(data)
		_, _ = hqc.HQC5().ImportPublicKey(data)
		_, _ = sk.Decapsulate(data)
	})
}
