package mayo_test

import (
	"crypto"
	"crypto/rand"
	"errors"
	"fmt"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/sign/exp/internal/sigtest"
	"gosuda.org/pqc/sign/exp/mayo"
)

var (
	_ crypto.Signer        = (*mayo.PrivateKey)(nil)
	_ crypto.MessageSigner = (*mayo.PrivateKey)(nil)
)

func ExampleGenerateKey() {
	sk, err := mayo.GenerateKey(mayo.MAYO1())
	if err != nil {
		panic(err)
	}
	defer sk.Destroy()

	sig, err := sk.SignMessage(rand.Reader, []byte("mayo message"), nil)
	if err != nil {
		panic(err)
	}
	fmt.Println(mayo.Verify(sk.PublicKey(), []byte("mayo message"), sig, nil) == nil)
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
		sigtest.CheckSignerContract(t, sk, func(msg, sig []byte, opts *pqc.SignOptions) error {
			return mayo.Verify(pk2, msg, sig, opts)
		})
		checkMAYOZeroValue(t)
	}
	sk2.Destroy()
	if _, err := sk2.SignMessage(rand.Reader, []byte("x"), nil); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("destroyed Sign err = %v, want ErrKeyDestroyed", err)
	}
}

func checkMAYOZeroValue(t *testing.T) {
	t.Helper()
	var zsk mayo.PrivateKey
	var zpk mayo.PublicKey
	if _, err := zsk.Seed(); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero-value MAYO Seed err = %v", err)
	}
	if zpk.Bytes() != nil {
		t.Fatal("zero-value MAYO pk returned non-nil Bytes")
	}
	if _, err := zsk.SignMessage(nil, []byte("x"), nil); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero-value Sign err = %v, want ErrInvalidKey", err)
	}
	if err := mayo.Verify(&zpk, []byte("x"), nil, nil); !errors.Is(err, pqc.ErrInvalidKey) {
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

	pk2, err := mayo.NewPublicKey(p, sk.PublicKey().Bytes())
	if err != nil || !pk2.Equal(sk.PublicKey()) {
		t.Fatalf("NewPublicKey round-trip: %v", err)
	}
	seed, err := sk.Seed()
	if err != nil {
		t.Fatalf("Seed: %v", err)
	}
	sk2, err := mayo.NewPrivateKey(p, seed)
	if err != nil || !sk2.Equal(sk) {
		t.Fatalf("NewPrivateKey round-trip: %v", err)
	}
	t.Cleanup(sk2.Destroy)
	return sk, pk2, sk2
}

func checkMAYOSignVerify(t *testing.T, p mayo.Parameters, sk *mayo.PrivateKey, pk *mayo.PublicKey) {
	t.Helper()
	opts := &pqc.SignOptions{Context: "mayo-ctx"}
	sig, err := sk.SignDeterministic([]byte("whipped uov msg"), opts)
	if err != nil {
		t.Fatalf("SignDeterministic: %v", err)
	}
	if len(sig) != p.SignatureSize() {
		t.Fatalf("sig len = %d, want %d", len(sig), p.SignatureSize())
	}
	if err := mayo.Verify(pk, []byte("whipped uov msg"), sig, opts); err != nil {
		t.Fatalf("Verify failed: %v", err)
	}
	bad := append([]byte(nil), sig...)
	bad[0] ^= 0x01
	if err := mayo.Verify(pk, []byte("whipped uov msg"), bad, opts); !errors.Is(err, pqc.ErrInvalidSignature) {
		t.Fatalf("tampered sig err = %v, want ErrInvalidSignature", err)
	}
	if err := mayo.Verify(pk, []byte("wrong msg"), sig, opts); !errors.Is(err, pqc.ErrInvalidSignature) {
		t.Fatalf("wrong msg err = %v, want ErrInvalidSignature", err)
	}
}

func TestMAYODeterministicKAT(t *testing.T) {
	p := mayo.MAYO2()
	digest, err := sigtest.ComputeSigTestVectorsSHA256("MAYO-2", p.PrivateKeySize(), 32, func(keySeed, msg []byte) ([]byte, []byte, error) {
		sk, err := mayo.NewPrivateKey(p, keySeed)
		if err != nil {
			return nil, nil, err
		}
		defer sk.Destroy()
		sig, err := sk.SignDeterministic(msg, nil)
		if err != nil {
			return nil, nil, err
		}
		if err := mayo.Verify(sk.PublicKey(), msg, sig, nil); err != nil {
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
