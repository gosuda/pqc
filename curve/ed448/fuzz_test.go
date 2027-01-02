package ed448_test

import (
	"testing"

	"gosuda.org/pqc/curve/ed448"
)

func FuzzEd448PublicKeyAndVerify(f *testing.F) {
	sk, err := ed448.ImportSeed(make([]byte, ed448.SeedSize))
	if err != nil {
		f.Fatalf("ImportSeed: %v", err)
	}
	defer sk.Destroy()
	validPK, err := sk.PublicKey().ExportRaw()
	if err != nil {
		f.Fatal(err)
	}
	validSig, err := sk.SignWithOptions([]byte("seed"), ed448.Options{Context: "ctx"})
	if err != nil {
		f.Fatalf("SignWithOptions: %v", err)
	}

	f.Add(validPK, []byte("seed"), validSig)
	f.Add(make([]byte, ed448.PublicKeySize), []byte{}, make([]byte, ed448.SignatureSize))
	f.Add([]byte{0x01}, []byte("short"), []byte{0x00})

	f.Fuzz(func(_ *testing.T, pkRaw, msg, sig []byte) {
		pk, err := ed448.ImportPublicKey(pkRaw)
		if err != nil {
			return
		}
		_, _ = pk.ExportRaw()
		_ = pk.Verify(msg, sig)
		ctx := ""
		if len(msg) > 0 {
			n := min(len(msg), ed448.ContextMaxSize+1)
			ctx = string(msg[:n])
		}
		_ = pk.VerifyContext(msg, sig, ctx)
		_ = pk.VerifyPreHash(msg, sig, []byte(ctx))
	})
}
