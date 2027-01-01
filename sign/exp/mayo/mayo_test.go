package mayo_test

import (
	"errors"
	"fmt"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/rng"
	"gosuda.org/pqc/sign/exp/internal/sigtest"
	"gosuda.org/pqc/sign/exp/mayo"
)

func ExampleGenerateKey() {
	sk, err := mayo.GenerateKey(mayo.MAYO1())
	if err != nil {
		panic(err)
	}
	defer sk.Destroy()

	sig, err := sk.Sign([]byte("mayo message"))
	if err != nil {
		panic(err)
	}
	fmt.Println(sk.PublicKey().Verify([]byte("mayo message"), sig) == nil)
	// Output:
	// true
}

func TestMAYORoundTripTamperAndDestroyed(t *testing.T) {
	for _, p := range []mayo.Parameters{mayo.MAYO1(), mayo.MAYO2(), mayo.MAYO3(), mayo.MAYO5()} {
		t.Run(p.String(), func(t *testing.T) {
			verifyMAYOParams(t, p)
		})
	}
	sizes := map[string]int{
		"mayo-1-pk": mayo.MAYO1().PublicKeySize(), "mayo-1-sk": mayo.MAYO1().PrivateKeySize(), "mayo-1-sig": mayo.MAYO1().SignatureSize(),
		"mayo-2-pk": mayo.MAYO2().PublicKeySize(), "mayo-2-sk": mayo.MAYO2().PrivateKeySize(), "mayo-2-sig": mayo.MAYO2().SignatureSize(),
		"mayo-3-pk": mayo.MAYO3().PublicKeySize(), "mayo-3-sk": mayo.MAYO3().PrivateKeySize(), "mayo-3-sig": mayo.MAYO3().SignatureSize(),
		"mayo-5-pk": mayo.MAYO5().PublicKeySize(), "mayo-5-sk": mayo.MAYO5().PrivateKeySize(), "mayo-5-sig": mayo.MAYO5().SignatureSize(),
	}
	if err := sigtest.VerifyMetaSizes("META.yml", sizes); err != nil {
		t.Fatal(err)
	}
}

func verifyMAYOParams(t *testing.T, p mayo.Parameters) {
	t.Helper()
	sk, pk2, sk2 := genAndRoundTripMAYO(t, p)
	checkMAYOSignVerify(t, p, sk, pk2)
	if p == mayo.MAYO2() {
		sigtest.CheckSignerContract(t, sk.AsSigner(), pk2.VerifyContext)
		checkMAYOZeroValue(t)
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

func checkMAYOZeroValue(t *testing.T) {
	t.Helper()
	var zsk mayo.PrivateKey
	var zpk mayo.PublicKey
	if _, err := zsk.ExportSeed(); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero-value MAYO ExportSeed err = %v", err)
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
	checkMAYOZeroValue(t)
	var zp mayo.Parameters
	if zp.String() != "mayo-invalid" || zp.PublicKeySize() != 0 {
		t.Fatalf("zero Parameters = %+v", zp)
	}
}

func genAndRoundTripMAYO(t *testing.T, p mayo.Parameters) (*mayo.PrivateKey, *mayo.PublicKey, *mayo.PrivateKey) {
	t.Helper()
	sk, err := mayo.GenerateKey(p)
	if err != nil {
		t.Fatalf("GenerateKey(%s): %v", p, err)
	}
	t.Cleanup(sk.Destroy)

	pkBytes, err := sk.PublicKey().ExportRaw()
	if err != nil {
		t.Fatalf("ExportRaw: %v", err)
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

func checkMAYOSignVerify(t *testing.T, p mayo.Parameters, sk *mayo.PrivateKey, pk *mayo.PublicKey) {
	t.Helper()
	opts := mayo.Options{Context: "mayo-ctx"}
	sig, err := sk.SignDeterministicWithOptions([]byte("whipped uov msg"), opts)
	if err != nil {
		t.Fatalf("SignDeterministic: %v", err)
	}
	if len(sig) != p.SignatureSize() {
		t.Fatalf("sig len = %d, want %d", len(sig), p.SignatureSize())
	}
	if err := pk.VerifyContext([]byte("whipped uov msg"), sig, opts.Context); err != nil {
		t.Fatalf("Verify failed: %v", err)
	}
	bad := append([]byte(nil), sig...)
	bad[0] ^= 0x01
	if err := pk.VerifyContext([]byte("whipped uov msg"), bad, opts.Context); !errors.Is(err, pqc.ErrInvalidSignature) {
		t.Fatalf("tampered sig err = %v, want ErrInvalidSignature", err)
	}
	if err := pk.VerifyContext([]byte("wrong msg"), sig, opts.Context); !errors.Is(err, pqc.ErrInvalidSignature) {
		t.Fatalf("wrong msg err = %v, want ErrInvalidSignature", err)
	}
}

func TestMAYODeterministicKAT(t *testing.T) {
	p := mayo.MAYO2()
	digest, err := sigtest.ComputeSigTestVectorsSHA256("MAYO-2", p.PrivateKeySize(), 32, func(keySeed, msg []byte) ([]byte, []byte, error) {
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
	p := mayo.MAYO1()
	sigtest.CheckKeygenEntropy(t, func(provider rng.Provider) (*mayo.PrivateKey, error) {
		return mayo.GenerateKeyWithRNG(p, provider)
	})
	sk, err := mayo.GenerateKey(p)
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
			return sk.SignWithOptions(msg, mayo.Options{Context: ctx, RNG: provider})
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
