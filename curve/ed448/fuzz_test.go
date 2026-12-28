package ed448_test

import (
	"testing"

	"gosuda.org/pqc/curve/ed448"
)

func FuzzEd448PublicKeyAndVerify(f *testing.F) {
	sk, err := ed448.NewPrivateKey(make([]byte, ed448.SeedSize))
	if err != nil {
		f.Fatalf("NewPrivateKey: %v", err)
	}
	defer sk.Destroy()
	validPK := sk.PublicKey().Bytes()
	validSig, err := sk.SignWithContext([]byte("seed"), []byte("ctx"))
	if err != nil {
		f.Fatalf("SignWithContext: %v", err)
	}

	f.Add(validPK, []byte("seed"), validSig)
	f.Add(make([]byte, ed448.PublicKeySize), []byte{}, make([]byte, ed448.SignatureSize))
	f.Add([]byte{0x01}, []byte("short"), []byte{0x00})

	f.Fuzz(func(_ *testing.T, pkRaw, msg, sig []byte) {
		pk, err := ed448.NewPublicKey(pkRaw)
		if err != nil {
			return
		}
		_ = pk.Bytes()
		_ = pk.Verify(msg, sig)
		ctx := ""
		if len(msg) > 0 {
			n := min(len(msg), ed448.ContextMaxSize+1)
			ctx = string(msg[:n])
		}
		_ = pk.VerifyWithOptions(msg, sig, &ed448.Options{Context: ctx})
		_ = pk.VerifyWithOptions(msg, sig, &ed448.Options{PreHash: true, Context: ctx})
	})
}
