package fndsa_test

import (
	"crypto"
	"crypto/rand"
	"errors"
	"fmt"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/sign/exp/fndsa"
	"gosuda.org/pqc/sign/exp/internal/sigtest"
)

var (
	_ crypto.Signer        = (*fndsa.PrivateKey)(nil)
	_ crypto.MessageSigner = (*fndsa.PrivateKey)(nil)
)

func ExampleGenerateKey() {
	sk, err := fndsa.GenerateKey(fndsa.FNDSA512())
	if err != nil {
		panic(err)
	}
	defer sk.Destroy()

	sig, err := sk.SignMessage(rand.Reader, []byte("fndsa message"), nil)
	if err != nil {
		panic(err)
	}
	fmt.Println(fndsa.Verify(sk.PublicKey(), []byte("fndsa message"), sig, nil) == nil)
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
		sigtest.CheckSignerContract(t, sk, func(msg, sig []byte, opts *pqc.SignOptions) error {
			return fndsa.Verify(pk2, msg, sig, opts)
		})
		checkFNDSAZeroValue(t)
	}
	sk2.Destroy()
	if _, err := sk2.SignMessage(rand.Reader, []byte("x"), nil); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("destroyed Sign err = %v, want ErrKeyDestroyed", err)
	}
}

func checkFNDSAZeroValue(t *testing.T) {
	t.Helper()
	var zsk fndsa.PrivateKey
	var zpk fndsa.PublicKey
	if _, err := zsk.Seed(); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero-value FN-DSA Seed err = %v", err)
	}
	if zpk.Bytes() != nil {
		t.Fatal("zero-value FN-DSA pk returned non-nil Bytes")
	}
	if _, err := zsk.SignMessage(nil, []byte("x"), nil); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero-value Sign err = %v, want ErrInvalidKey", err)
	}
	if err := fndsa.Verify(&zpk, []byte("x"), nil, nil); !errors.Is(err, pqc.ErrInvalidKey) {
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

	pkBytes := sk.PublicKey().Bytes()
	if len(pkBytes) != p.PublicKeySize() {
		t.Fatalf("pk len = %d, want %d", len(pkBytes), p.PublicKeySize())
	}
	pk2, err := fndsa.NewPublicKey(p, pkBytes)
	if err != nil || !pk2.Equal(sk.PublicKey()) {
		t.Fatalf("NewPublicKey round-trip: %v", err)
	}
	seed, err := sk.Seed()
	if err != nil {
		t.Fatalf("Seed: %v", err)
	}
	sk2, err := fndsa.NewPrivateKey(p, seed)
	if err != nil || !sk2.Equal(sk) {
		t.Fatalf("NewPrivateKey round-trip: %v", err)
	}
	t.Cleanup(sk2.Destroy)
	return sk, pk2, sk2
}

func checkFNDSASignVerify(t *testing.T, p fndsa.Parameters, sk *fndsa.PrivateKey, pk *fndsa.PublicKey) {
	t.Helper()
	opts := &pqc.SignOptions{Context: "fndsa-ctx"}
	sig, err := sk.SignDeterministic([]byte("ntru lattice signature"), opts)
	if err != nil {
		t.Fatalf("SignDeterministic: %v", err)
	}
	if len(sig) != p.SignatureSize() {
		t.Fatalf("sig len = %d, want %d", len(sig), p.SignatureSize())
	}
	if err := fndsa.Verify(pk, []byte("ntru lattice signature"), sig, opts); err != nil {
		t.Fatalf("Verify failed: %v", err)
	}
	bad := append([]byte(nil), sig...)
	bad[50] ^= 0x01
	if err := fndsa.Verify(pk, []byte("ntru lattice signature"), bad, opts); !errors.Is(err, pqc.ErrInvalidSignature) {
		t.Fatalf("tampered sig err = %v, want ErrInvalidSignature", err)
	}
	if err := fndsa.Verify(pk, []byte("wrong msg"), sig, opts); !errors.Is(err, pqc.ErrInvalidSignature) {
		t.Fatalf("wrong msg err = %v, want ErrInvalidSignature", err)
	}
}

func TestFNDSADeterministicKAT(t *testing.T) {
	p := fndsa.FNDSA512()
	digest, err := sigtest.ComputeSigTestVectorsSHA256("FN-DSA-512", p.PrivateKeySize(), 32, func(keySeed, msg []byte) ([]byte, []byte, error) {
		sk, err := fndsa.NewPrivateKey(p, keySeed)
		if err != nil {
			return nil, nil, err
		}
		defer sk.Destroy()
		sig, err := sk.SignDeterministic(msg, nil)
		if err != nil {
			return nil, nil, err
		}
		if err := fndsa.Verify(sk.PublicKey(), msg, sig, nil); err != nil {
			return nil, nil, err
		}
		return sk.PublicKey().Bytes(), sig, nil
	})
	if err != nil {
		t.Fatalf("ComputeSigTestVectorsSHA256: %v", err)
	}
	if err := sigtest.VerifyMetaDigest("META.yml", digest); err != nil {
		t.Fatal(err)
	}
}
