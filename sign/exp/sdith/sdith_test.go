package sdith_test

import (
	"errors"
	"fmt"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/rng"
	"gosuda.org/pqc/sign/exp/internal/sigtest"
	"gosuda.org/pqc/sign/exp/sdith"
)

func ExampleGenerateKey() {
	sk, err := sdith.GenerateKey(sdith.SDitHL1GF256())
	if err != nil {
		panic(err)
	}
	defer sk.Destroy()

	sig, err := sk.Sign([]byte("sdith message"))
	if err != nil {
		panic(err)
	}
	fmt.Println(sk.PublicKey().Verify([]byte("sdith message"), sig) == nil)
	// Output:
	// true
}

func TestSDitHAllParameterSetsRoundTripAndTamper(t *testing.T) {
	for _, p := range []sdith.Parameters{sdith.SDitHL1GF256(), sdith.SDitHL3GF256(), sdith.SDitHL5GF256()} {
		t.Run(p.String(), func(t *testing.T) {
			verifySDitHParams(t, p)
		})
	}
	sizes := map[string]int{
		"sdith-l1-gf256-pk": sdith.SDitHL1GF256().PublicKeySize(), "sdith-l1-gf256-sk": sdith.SDitHL1GF256().PrivateKeySize(), "sdith-l1-gf256-sig": sdith.SDitHL1GF256().SignatureSize(),
		"sdith-l3-gf256-pk": sdith.SDitHL3GF256().PublicKeySize(), "sdith-l3-gf256-sk": sdith.SDitHL3GF256().PrivateKeySize(), "sdith-l3-gf256-sig": sdith.SDitHL3GF256().SignatureSize(),
		"sdith-l5-gf256-pk": sdith.SDitHL5GF256().PublicKeySize(), "sdith-l5-gf256-sk": sdith.SDitHL5GF256().PrivateKeySize(), "sdith-l5-gf256-sig": sdith.SDitHL5GF256().SignatureSize(),
	}
	if err := sigtest.VerifyMetaSizes("META.yml", sizes); err != nil {
		t.Fatal(err)
	}
}

func verifySDitHParams(t *testing.T, p sdith.Parameters) {
	t.Helper()
	sk, pk2, sk2 := genAndRoundTripSDitH(t, p)
	checkSDitHSignVerify(t, p, sk, pk2)
	if p == sdith.SDitHL1GF256() {
		sigtest.CheckSignerContract(t, sk.AsSigner(), pk2.VerifyContext)
		checkSDitHZeroValue(t)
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

func checkSDitHZeroValue(t *testing.T) {
	t.Helper()
	var zsk sdith.PrivateKey
	var zpk sdith.PublicKey
	if _, err := zsk.ExportSeed(); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero-value SDitH ExportSeed err = %v", err)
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
	checkSDitHZeroValue(t)
	var zp sdith.Parameters
	if zp.String() != "sdith-invalid" || zp.PublicKeySize() != 0 {
		t.Fatalf("zero Parameters = %+v", zp)
	}
}

func genAndRoundTripSDitH(t *testing.T, p sdith.Parameters) (*sdith.PrivateKey, *sdith.PublicKey, *sdith.PrivateKey) {
	t.Helper()
	sk, err := sdith.GenerateKey(p)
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

func checkSDitHSignVerify(t *testing.T, p sdith.Parameters, sk *sdith.PrivateKey, pk *sdith.PublicKey) {
	t.Helper()
	opts := sdith.Options{Context: "sdith-ctx"}
	sig, err := sk.SignDeterministicWithOptions([]byte("syndrome decoding zk proof"), opts)
	if err != nil {
		t.Fatalf("SignDeterministic: %v", err)
	}
	if len(sig) != p.SignatureSize() {
		t.Fatalf("sig len = %d, want %d", len(sig), p.SignatureSize())
	}
	if err := pk.VerifyContext([]byte("syndrome decoding zk proof"), sig, opts.Context); err != nil {
		t.Fatalf("Verify failed: %v", err)
	}
	bad := append([]byte(nil), sig...)
	bad[len(bad)-1] ^= 0x40
	if err := pk.VerifyContext([]byte("syndrome decoding zk proof"), bad, opts.Context); !errors.Is(err, pqc.ErrInvalidSignature) {
		t.Fatalf("tampered sig err = %v, want ErrInvalidSignature", err)
	}
	if err := pk.VerifyContext([]byte("wrong msg"), sig, opts.Context); !errors.Is(err, pqc.ErrInvalidSignature) {
		t.Fatalf("wrong msg err = %v, want ErrInvalidSignature", err)
	}
}

func TestSDitHDeterministicKAT(t *testing.T) {
	p := sdith.SDitHL1GF256()
	digest, err := sigtest.ComputeSigTestVectorsSHA256("SDitH-L1-GF256", p.PrivateKeySize(), 32, func(keySeed, msg []byte) ([]byte, []byte, error) {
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
	p := sdith.SDitHL1GF256()
	sigtest.CheckKeygenEntropy(t, func(provider rng.Provider) (*sdith.PrivateKey, error) {
		return sdith.GenerateKeyWithRNG(p, provider)
	})
	sk, err := sdith.GenerateKey(p)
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
			return sk.SignWithOptions(msg, sdith.Options{Context: ctx, RNG: provider})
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
