package fndsa_test

import (
	"errors"
	"fmt"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/rng"
	"gosuda.org/pqc/sign/exp/fndsa"
	"gosuda.org/pqc/sign/exp/internal/sigtest"
)

func ExampleGenerateKey() {
	sk, err := fndsa.GenerateKey(fndsa.FNDSA512())
	if err != nil {
		panic(err)
	}
	defer sk.Destroy()

	sig, err := sk.Sign([]byte("fndsa message"))
	if err != nil {
		panic(err)
	}
	fmt.Println(sk.PublicKey().Verify([]byte("fndsa message"), sig) == nil)
	// Output:
	// true
}

func TestFNDSABothParameterSetsRoundTripAndTamper(t *testing.T) {
	for _, p := range []fndsa.Parameters{fndsa.FNDSA512(), fndsa.FNDSA1024()} {
		t.Run(p.String(), func(t *testing.T) {
			verifyFNDSAParams(t, p)
		})
	}
	sizes := map[string]int{
		"fndsa-512-pk": fndsa.FNDSA512().PublicKeySize(), "fndsa-512-sk": fndsa.FNDSA512().PrivateKeySize(), "fndsa-512-sig": fndsa.FNDSA512().SignatureSize(),
		"fndsa-1024-pk": fndsa.FNDSA1024().PublicKeySize(), "fndsa-1024-sk": fndsa.FNDSA1024().PrivateKeySize(), "fndsa-1024-sig": fndsa.FNDSA1024().SignatureSize(),
	}
	if err := sigtest.VerifyMetaSizes("META.yml", sizes); err != nil {
		t.Fatal(err)
	}
}

func verifyFNDSAParams(t *testing.T, p fndsa.Parameters) {
	t.Helper()
	sk, pk2, sk2 := genAndRoundTripFNDSA(t, p)
	checkFNDSASignVerify(t, p, sk, pk2)
	if p == fndsa.FNDSA512() {
		sigtest.CheckSignerContract(t, sk.AsSigner(), pk2.VerifyContext)
		checkFNDSAZeroValue(t)
	}
	adapter := sk2.AsSigner()
	sk2.Destroy()
	if _, err := sk2.Sign([]byte("x")); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("destroyed Sign err = %v, want ErrKeyDestroyed", err)
	}
	if _, err := adapter.SignMessage(nil, []byte("x"), nil); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("destroyed adapter SignMessage err = %v, want ErrKeyDestroyed", err)
	}
}

func checkFNDSAZeroValue(t *testing.T) {
	t.Helper()
	var zsk fndsa.PrivateKey
	var zpk fndsa.PublicKey
	if _, err := zsk.ExportSeed(); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero-value FN-DSA ExportSeed err = %v", err)
	}
	if raw, err := zpk.ExportRaw(); raw != nil || !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero-value ExportRaw = %x, %v", raw, err)
	}
	if _, err := zsk.Sign([]byte("x")); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero-value Sign err = %v, want ErrInvalidKey", err)
	}
	if err := zpk.Verify([]byte("x"), nil); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero-value Verify err = %v, want ErrInvalidKey", err)
	}
}

func TestZeroValueAndNilSafety(t *testing.T) {
	checkFNDSAZeroValue(t)
	var zp fndsa.Parameters
	if zp.String() != "fndsa-invalid" || zp.PublicKeySize() != 0 {
		t.Fatalf("zero Parameters = %+v", zp)
	}
}

func genAndRoundTripFNDSA(t *testing.T, p fndsa.Parameters) (*fndsa.PrivateKey, *fndsa.PublicKey, *fndsa.PrivateKey) {
	t.Helper()
	sk, err := fndsa.GenerateKey(p)
	if err != nil {
		t.Fatalf("GenerateKey(%s): %v", p, err)
	}
	t.Cleanup(sk.Destroy)

	pkBytes, err := sk.PublicKey().ExportRaw()
	if err != nil {
		t.Fatalf("ExportRaw: %v", err)
	}
	if len(pkBytes) != p.PublicKeySize() {
		t.Fatalf("pk len = %d, want %d", len(pkBytes), p.PublicKeySize())
	}
	pk2, err := p.ImportPublicKey(pkBytes)
	clear(pkBytes)
	if err != nil || !pk2.Equal(sk.PublicKey()) {
		t.Fatalf("ImportPublicKey round-trip: %v", err)
	}
	seed, err := sk.ExportSeed()
	if err != nil {
		t.Fatalf("ExportSeed: %v", err)
	}
	sk2, err := p.ImportSeed(seed)
	pqc.ClearBytes(seed)
	if err != nil || !sk2.Equal(sk) {
		t.Fatalf("ImportSeed round-trip: %v", err)
	}
	t.Cleanup(sk2.Destroy)
	return sk, pk2, sk2
}

func checkFNDSASignVerify(t *testing.T, p fndsa.Parameters, sk *fndsa.PrivateKey, pk *fndsa.PublicKey) {
	t.Helper()
	opts := fndsa.Options{Context: "fndsa-ctx"}
	sig, err := sk.SignDeterministicWithOptions([]byte("ntru lattice signature"), opts)
	if err != nil {
		t.Fatalf("SignDeterministic: %v", err)
	}
	if len(sig) != p.SignatureSize() {
		t.Fatalf("sig len = %d, want %d", len(sig), p.SignatureSize())
	}
	if err := pk.VerifyContext([]byte("ntru lattice signature"), sig, opts.Context); err != nil {
		t.Fatalf("Verify failed: %v", err)
	}
	bad := append([]byte(nil), sig...)
	bad[50] ^= 0x01
	if err := pk.VerifyContext([]byte("ntru lattice signature"), bad, opts.Context); !errors.Is(err, pqc.ErrInvalidSignature) {
		t.Fatalf("tampered sig err = %v, want ErrInvalidSignature", err)
	}
	if err := pk.VerifyContext([]byte("wrong msg"), sig, opts.Context); !errors.Is(err, pqc.ErrInvalidSignature) {
		t.Fatalf("wrong msg err = %v, want ErrInvalidSignature", err)
	}
}

func TestFNDSADeterministicKAT(t *testing.T) {
	p := fndsa.FNDSA512()
	digest, err := sigtest.ComputeSigTestVectorsSHA256("FN-DSA-512", p.PrivateKeySize(), 32, func(keySeed, msg []byte) ([]byte, []byte, error) {
		sk, err := p.ImportSeed(keySeed)
		if err != nil {
			return nil, nil, err
		}
		defer sk.Destroy()
		sig, err := sk.SignDeterministic(msg)
		if err != nil {
			return nil, nil, err
		}
		if err := sk.PublicKey().Verify(msg, sig); err != nil {
			return nil, nil, err
		}
		raw, err := sk.PublicKey().ExportRaw()
		return raw, sig, err
	})
	if err != nil {
		t.Fatalf("ComputeSigTestVectorsSHA256: %v", err)
	}
	if err := sigtest.VerifyMetaDigest("META.yml", digest); err != nil {
		t.Fatal(err)
	}
}

func TestEntropyAndSupport(t *testing.T) {
	p := fndsa.FNDSA512()
	sigtest.CheckKeygenEntropy(t, func(provider rng.Provider) (*fndsa.PrivateKey, error) {
		return fndsa.GenerateKeyWithRNG(p, provider)
	})
	sk, err := fndsa.GenerateKey(p)
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	pk := sk.PublicKey()
	sigtest.CheckSupport(t, p.Support, pqc.OpGenerateKey, pqc.OpImportSeed, pqc.OpImportPublicKey)
	sigtest.CheckSupport(t, pk.Support, pqc.OpVerify, pqc.OpExportRaw)
	sigtest.CheckSupport(t, sk.Support, pqc.OpSign, pqc.OpSignDeterministic, pqc.OpExportSeed)
	sigtest.CheckSigningEntropy(t, sigtest.Signing{
		Sign: func(msg []byte, ctx string, provider rng.Provider) ([]byte, error) {
			return sk.SignWithOptions(msg, fndsa.Options{Context: ctx, RNG: provider})
		},
		Verify:  pk.VerifyContext,
		Destroy: sk.Destroy,
	})
	sk.Destroy()
	if support := sk.Support(pqc.OpExportSeed); support.Allowed || !errors.Is(support.Reason, pqc.ErrKeyDestroyed) {
		t.Fatalf("destroyed ExportSeed support: %+v", support)
	}
	if raw, err := sk.ExportSeed(); raw != nil || !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("destroyed ExportSeed: %v", err)
	}
}
