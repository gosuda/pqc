package uov_test

import (
	"errors"
	"fmt"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/rng"
	"gosuda.org/pqc/sign/exp/internal/sigtest"
	"gosuda.org/pqc/sign/exp/uov"
)

func ExampleGenerateKey() {
	sk, err := uov.GenerateKey(uov.OVIp())
	if err != nil {
		panic(err)
	}
	defer sk.Destroy()

	sig, err := sk.Sign([]byte("uov message"))
	if err != nil {
		panic(err)
	}
	fmt.Println(sk.PublicKey().Verify([]byte("uov message"), sig) == nil)
	// Output:
	// true
}

func TestUOVRoundTripTamperAndDestroyed(t *testing.T) {
	for _, p := range []uov.Parameters{uov.OVIp(), uov.OVIs(), uov.OVIII(), uov.OVV()} {
		t.Run(p.String(), func(t *testing.T) {
			verifyUOVParams(t, p)
		})
	}
	sizes := map[string]int{
		"ov-ip-pk": uov.OVIp().PublicKeySize(), "ov-ip-sk": uov.OVIp().PrivateKeySize(), "ov-ip-sig": uov.OVIp().SignatureSize(),
		"ov-is-pk": uov.OVIs().PublicKeySize(), "ov-is-sk": uov.OVIs().PrivateKeySize(), "ov-is-sig": uov.OVIs().SignatureSize(),
		"ov-iii-pk": uov.OVIII().PublicKeySize(), "ov-iii-sk": uov.OVIII().PrivateKeySize(), "ov-iii-sig": uov.OVIII().SignatureSize(),
		"ov-v-pk": uov.OVV().PublicKeySize(), "ov-v-sk": uov.OVV().PrivateKeySize(), "ov-v-sig": uov.OVV().SignatureSize(),
	}
	if err := sigtest.VerifyMetaSizes("META.yml", sizes); err != nil {
		t.Fatal(err)
	}
}

func verifyUOVParams(t *testing.T, p uov.Parameters) {
	t.Helper()
	sk, pk2, sk2 := genAndRoundTripUOV(t, p)
	checkUOVSignVerify(t, p, sk, pk2)
	if p == uov.OVIp() {
		sigtest.CheckSignerContract(t, sk.AsSigner(), pk2.VerifyContext)
		checkUOVZeroValue(t)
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

func checkUOVZeroValue(t *testing.T) {
	t.Helper()
	var zsk uov.PrivateKey
	var zpk uov.PublicKey
	if _, err := zsk.ExportSeed(); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero-value UOV ExportSeed err = %v", err)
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
	checkUOVZeroValue(t)
	var zp uov.Parameters
	if zp.String() != "uov-invalid" || zp.PublicKeySize() != 0 {
		t.Fatalf("zero Parameters = %+v", zp)
	}
}

func genAndRoundTripUOV(t *testing.T, p uov.Parameters) (*uov.PrivateKey, *uov.PublicKey, *uov.PrivateKey) {
	t.Helper()
	sk, err := uov.GenerateKey(p)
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

func checkUOVSignVerify(t *testing.T, p uov.Parameters, sk *uov.PrivateKey, pk *uov.PublicKey) {
	t.Helper()
	opts := uov.Options{Context: "uov-ctx"}
	sig, err := sk.SignDeterministicWithOptions([]byte("multivariate msg"), opts)
	if err != nil {
		t.Fatalf("SignDeterministic: %v", err)
	}
	if len(sig) != p.SignatureSize() {
		t.Fatalf("sig len = %d, want %d", len(sig), p.SignatureSize())
	}
	if err := pk.VerifyContext([]byte("multivariate msg"), sig, opts.Context); err != nil {
		t.Fatalf("Verify failed: %v", err)
	}
	bad := append([]byte(nil), sig...)
	bad[0] ^= 0x01
	if err := pk.VerifyContext([]byte("multivariate msg"), bad, opts.Context); !errors.Is(err, pqc.ErrInvalidSignature) {
		t.Fatalf("tampered sig err = %v, want ErrInvalidSignature", err)
	}
	if err := pk.VerifyContext([]byte("wrong msg"), sig, opts.Context); !errors.Is(err, pqc.ErrInvalidSignature) {
		t.Fatalf("wrong msg err = %v, want ErrInvalidSignature", err)
	}
}

func TestUOVDeterministicKAT(t *testing.T) {
	p := uov.OVIp()
	digest, err := sigtest.ComputeSigTestVectorsSHA256("OV-Ip", p.PrivateKeySize(), 32, func(keySeed, msg []byte) ([]byte, []byte, error) {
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
	p := uov.OVIs()
	sigtest.CheckKeygenEntropy(t, func(provider rng.Provider) (*uov.PrivateKey, error) {
		return uov.GenerateKeyWithRNG(p, provider)
	})
	sk, err := uov.GenerateKey(p)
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
			return sk.SignWithOptions(msg, uov.Options{Context: ctx, RNG: provider})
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
