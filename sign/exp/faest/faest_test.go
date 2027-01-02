package faest_test

import (
	"bytes"
	"errors"
	"fmt"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/rng"
	"gosuda.org/pqc/sign/exp/faest"
	"gosuda.org/pqc/sign/exp/internal/sigtest"
)

func ExampleGenerateKey() {
	sk, err := faest.GenerateKey(faest.FAEST128f())
	if err != nil {
		panic(err)
	}
	defer sk.Destroy()

	sig, err := sk.Sign([]byte("faest message"))
	if err != nil {
		panic(err)
	}
	fmt.Println(sk.PublicKey().Verify([]byte("faest message"), sig) == nil)
	// Output:
	// true
}

func TestFAESTAllParameterSetsRoundTripAndTamper(t *testing.T) {
	all := []faest.Parameters{faest.FAEST128f(), faest.FAEST128s(), faest.FAEST192f(), faest.FAEST256f()}
	for _, p := range all {
		t.Run(p.String(), func(t *testing.T) {
			verifyFAESTParams(t, p)
		})
	}
	sizes := map[string]int{
		"faest-128f-pk": faest.FAEST128f().PublicKeySize(), "faest-128f-sk": faest.FAEST128f().PrivateKeySize(), "faest-128f-sig": faest.FAEST128f().SignatureSize(),
		"faest-128s-pk": faest.FAEST128s().PublicKeySize(), "faest-128s-sk": faest.FAEST128s().PrivateKeySize(), "faest-128s-sig": faest.FAEST128s().SignatureSize(),
		"faest-192f-pk": faest.FAEST192f().PublicKeySize(), "faest-192f-sk": faest.FAEST192f().PrivateKeySize(), "faest-192f-sig": faest.FAEST192f().SignatureSize(),
		"faest-256f-pk": faest.FAEST256f().PublicKeySize(), "faest-256f-sk": faest.FAEST256f().PrivateKeySize(), "faest-256f-sig": faest.FAEST256f().SignatureSize(),
	}
	if err := sigtest.VerifyMetaSizes("META.yml", sizes); err != nil {
		t.Fatal(err)
	}
}

func verifyFAESTParams(t *testing.T, p faest.Parameters) {
	t.Helper()
	sk, pk2, sk2 := genAndRoundTripFAEST(t, p)
	checkFAESTSignVerify(t, p, sk, pk2)
	if p == faest.FAEST128f() {
		sigtest.CheckSignerContract(t, sk.AsSigner(), pk2.VerifyContext)
		checkFAESTZeroValue(t)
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

func checkFAESTZeroValue(t *testing.T) {
	t.Helper()
	var zsk faest.PrivateKey
	var zpk faest.PublicKey
	if _, err := zsk.ExportSeed(); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero-value FAEST ExportSeed err = %v", err)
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
	checkFAESTZeroValue(t)
	var zp faest.Parameters
	if zp.String() != "faest-invalid" || zp.PublicKeySize() != 0 {
		t.Fatalf("zero Parameters = %+v", zp)
	}
}

func genAndRoundTripFAEST(t *testing.T, p faest.Parameters) (*faest.PrivateKey, *faest.PublicKey, *faest.PrivateKey) {
	t.Helper()
	sk, err := faest.GenerateKey(p)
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
	raw, err := sk.ExportSeed()
	if err != nil {
		t.Fatalf("ExportSeed: %v", err)
	}
	sk2, err := p.ImportSeed(raw)
	pqc.ClearBytes(raw)
	if err != nil || !sk2.Equal(sk) {
		t.Fatalf("ImportSeed round-trip: %v", err)
	}
	t.Cleanup(sk2.Destroy)
	return sk, pk2, sk2
}

func checkFAESTSignVerify(t *testing.T, p faest.Parameters, sk *faest.PrivateKey, pk *faest.PublicKey) {
	t.Helper()
	opts := faest.Options{Context: "faest-ctx"}
	sig, err := sk.SignDeterministicWithOptions([]byte("aes owf zk proof"), opts)
	if err != nil {
		t.Fatalf("SignDeterministic: %v", err)
	}
	if len(sig) != p.SignatureSize() {
		t.Fatalf("sig len = %d, want %d", len(sig), p.SignatureSize())
	}
	if err := pk.VerifyContext([]byte("aes owf zk proof"), sig, opts.Context); err != nil {
		t.Fatalf("Verify failed: %v", err)
	}
	bad := append([]byte(nil), sig...)
	bad[len(bad)-1] ^= 0x80
	if err := pk.VerifyContext([]byte("aes owf zk proof"), bad, opts.Context); !errors.Is(err, pqc.ErrInvalidSignature) {
		t.Fatalf("tampered sig err = %v, want ErrInvalidSignature", err)
	}
	if err := pk.VerifyContext([]byte("wrong msg"), sig, opts.Context); !errors.Is(err, pqc.ErrInvalidSignature) {
		t.Fatalf("wrong msg err = %v, want ErrInvalidSignature", err)
	}
}

func TestFAESTDeterministicKAT(t *testing.T) {
	p := faest.FAEST128f()
	digest, err := sigtest.ComputeSigTestVectorsSHA256("FAEST-128f", p.PrivateKeySize(), 32, func(keySeed, msg []byte) ([]byte, []byte, error) {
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
	p := faest.FAEST128f()
	sigtest.CheckKeygenEntropy(t, func(provider rng.Provider) (*faest.PrivateKey, error) {
		return faest.GenerateKeyWithRNG(p, provider)
	})
	sk, err := faest.GenerateKey(p)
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
			return sk.SignWithOptions(msg, faest.Options{Context: ctx, RNG: provider})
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

func TestSeedToOwnership(t *testing.T) {
	p := faest.FAEST128f()
	sk, err := faest.GenerateKey(p)
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	want, err := sk.ExportSeed()
	if err != nil {
		t.Fatal(err)
	}
	defer clear(want)
	dst := make([]byte, p.PrivateKeySize())
	defer clear(dst)
	allocs := testing.AllocsPerRun(100, func() {
		if err := sk.SeedTo(dst); err != nil {
			t.Fatal(err)
		}
	})
	if allocs != 0 || !bytes.Equal(dst, want) {
		t.Fatalf("SeedTo: allocations = %g, matches export = %v", allocs, bytes.Equal(dst, want))
	}
	clear(dst)
	checkSeedRejection(t, sk, len(dst)-1, pqc.ErrShortBuffer)
	checkSeedRejection(t, sk, len(dst)+1, pqc.ErrShortBuffer)
	checkSeedRejection(t, new(faest.PrivateKey), len(dst), pqc.ErrInvalidKey)
	sk.Destroy()
	checkSeedRejection(t, sk, len(dst), pqc.ErrKeyDestroyed)
}

func checkSeedRejection(t *testing.T, sk *faest.PrivateKey, n int, reason error) {
	t.Helper()
	input := bytes.Repeat([]byte{0x5c}, n)
	dst := bytes.Clone(input)
	if err := sk.SeedTo(dst); !errors.Is(err, reason) || !bytes.Equal(input, dst) {
		t.Fatalf("SeedTo(%d): error = %v, destination changed = %v", n, err, !bytes.Equal(input, dst))
	}
}
