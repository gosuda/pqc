package mlkem_test

import (
	"testing"

	"gosuda.org/pqc/kem/mlkem"
)

const maxFuzzInput = 65536

func newDeterministicMLKEMKey(f *testing.F, params mlkem.Parameters) *mlkem.PrivateKey {
	f.Helper()
	var seed [mlkem.SeedSize]byte
	for i := range seed {
		seed[i] = byte(i + 31)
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

func seedMLKEMCorpus(f *testing.F, params mlkem.Parameters, sk *mlkem.PrivateKey) {
	f.Helper()
	f.Add([]byte(nil))
	f.Add([]byte{})
	// Truncated key / ciphertext.
	f.Add(filledBytes(32, 0xaa))
	// Non-canonical all-0xFF public key (fails FIPS 203 Section 7.2 modulus check).
	f.Add(filledBytes(params.PublicKeySize(), 0xff))
	// All-0xFF ciphertext triggering implicit rejection.
	f.Add(filledBytes(params.CiphertextSize(), 0xff))
	// Valid public key, seed, expanded private key, and ciphertext.
	raw, err := sk.PublicKey().ExportRaw()
	if err != nil {
		f.Fatal(err)
	}
	f.Add(raw)
	if seed, err := sk.ExportSeed(); err == nil {
		f.Add(seed)
	}
	if exp, err := sk.ExportExpanded(); err == nil {
		f.Add(exp)
	}
	_, ct, err := sk.PublicKey().Encapsulate()
	if err != nil {
		f.Fatal(err)
	}
	f.Add(ct)
}

func FuzzMLKEMDecoders(f *testing.F) {
	params := mlkem.MLKEM768()
	sk := newDeterministicMLKEMKey(f, params)
	defer sk.Destroy()
	seedMLKEMCorpus(f, params, sk)

	f.Fuzz(func(t *testing.T, data []byte) {
		if len(data) > maxFuzzInput {
			return
		}
		_, _ = mlkem.MLKEM512().ImportPublicKey(data)
		_, _ = params.ImportPublicKey(data)
		_, _ = mlkem.MLKEM1024().ImportPublicKey(data)
		if k, err := params.ImportSeed(data); err == nil {
			k.Destroy()
		}
		if k, err := params.ImportExpandedKey(data); err == nil {
			k.Destroy()
		}
		_, _ = sk.Decapsulate(data)
	})
}
