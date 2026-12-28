package faest_test

import (
	"crypto"
	"crypto/rand"
	"errors"
	"fmt"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/sign/exp/faest"
	"gosuda.org/pqc/sign/exp/internal/sigtest"
)

var (
	_ crypto.Signer        = (*faest.PrivateKey)(nil)
	_ crypto.MessageSigner = (*faest.PrivateKey)(nil)
)

func ExampleGenerateKey() {
	sk, err := faest.GenerateKey(faest.FAEST128f())
	if err != nil {
		panic(err)
	}
	defer sk.Destroy()

	sig, err := sk.SignMessage(rand.Reader, []byte("faest message"), nil)
	if err != nil {
		panic(err)
	}
	fmt.Println(faest.Verify(sk.PublicKey(), []byte("faest message"), sig, nil) == nil)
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
		sigtest.CheckSignerContract(t, sk, func(msg, sig []byte, opts *pqc.SignOptions) error {
			return faest.Verify(pk2, msg, sig, opts)
		})
		checkFAESTZeroValue(t)
	}
	sk2.Destroy()
	if _, err := sk2.SignMessage(rand.Reader, []byte("x"), nil); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("destroyed Sign err = %v, want ErrKeyDestroyed", err)
	}
}

func checkFAESTZeroValue(t *testing.T) {
	t.Helper()
	var zsk faest.PrivateKey
	var zpk faest.PublicKey
	if _, err := zsk.Bytes(); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero-value FAEST Bytes err = %v", err)
	}
	if zpk.Bytes() != nil {
		t.Fatal("zero-value FAEST pk returned non-nil Bytes")
	}
	if _, err := zsk.SignMessage(nil, []byte("x"), nil); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero-value Sign err = %v, want ErrInvalidKey", err)
	}
	if err := faest.Verify(&zpk, []byte("x"), nil, nil); !errors.Is(err, pqc.ErrInvalidKey) {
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

	pk2, err := faest.NewPublicKey(p, sk.PublicKey().Bytes())
	if err != nil || !pk2.Equal(sk.PublicKey()) {
		t.Fatalf("NewPublicKey round-trip: %v", err)
	}
	raw, err := sk.Bytes()
	if err != nil {
		t.Fatalf("Bytes: %v", err)
	}
	sk2, err := faest.NewPrivateKey(p, raw)
	if err != nil || !sk2.Equal(sk) {
		t.Fatalf("NewPrivateKey round-trip: %v", err)
	}
	t.Cleanup(sk2.Destroy)
	return sk, pk2, sk2
}

func checkFAESTSignVerify(t *testing.T, p faest.Parameters, sk *faest.PrivateKey, pk *faest.PublicKey) {
	t.Helper()
	opts := &pqc.SignOptions{Context: "faest-ctx"}
	sig, err := sk.SignDeterministic([]byte("aes owf zk proof"), opts)
	if err != nil {
		t.Fatalf("SignDeterministic: %v", err)
	}
	if len(sig) != p.SignatureSize() {
		t.Fatalf("sig len = %d, want %d", len(sig), p.SignatureSize())
	}
	if err := faest.Verify(pk, []byte("aes owf zk proof"), sig, opts); err != nil {
		t.Fatalf("Verify failed: %v", err)
	}
	bad := append([]byte(nil), sig...)
	bad[len(bad)-1] ^= 0x80
	if err := faest.Verify(pk, []byte("aes owf zk proof"), bad, opts); !errors.Is(err, pqc.ErrInvalidSignature) {
		t.Fatalf("tampered sig err = %v, want ErrInvalidSignature", err)
	}
	if err := faest.Verify(pk, []byte("wrong msg"), sig, opts); !errors.Is(err, pqc.ErrInvalidSignature) {
		t.Fatalf("wrong msg err = %v, want ErrInvalidSignature", err)
	}
}

func TestFAESTDeterministicKAT(t *testing.T) {
	p := faest.FAEST128f()
	digest, err := sigtest.ComputeSigTestVectorsSHA256("FAEST-128f", p.PrivateKeySize(), 32, func(keySeed, msg []byte) ([]byte, []byte, error) {
		sk, err := faest.NewPrivateKey(p, keySeed)
		if err != nil {
			return nil, nil, err
		}
		defer sk.Destroy()
		sig, err := sk.SignDeterministic(msg, nil)
		if err != nil {
			return nil, nil, err
		}
		if err := faest.Verify(sk.PublicKey(), msg, sig, nil); err != nil {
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
