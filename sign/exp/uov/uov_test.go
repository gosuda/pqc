package uov_test

import (
	"crypto"
	"crypto/rand"
	"errors"
	"fmt"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/sign/exp/internal/sigtest"
	"gosuda.org/pqc/sign/exp/uov"
)

var (
	_ crypto.Signer        = (*uov.PrivateKey)(nil)
	_ crypto.MessageSigner = (*uov.PrivateKey)(nil)
)

func ExampleGenerateKey() {
	sk, err := uov.GenerateKey(uov.OVIp())
	if err != nil {
		panic(err)
	}
	defer sk.Destroy()

	sig, err := sk.SignMessage(rand.Reader, []byte("uov message"), nil)
	if err != nil {
		panic(err)
	}
	fmt.Println(uov.Verify(sk.PublicKey(), []byte("uov message"), sig, nil) == nil)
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
		sigtest.CheckSignerContract(t, sk, func(msg, sig []byte, opts *pqc.SignOptions) error {
			return uov.Verify(pk2, msg, sig, opts)
		})
		checkUOVZeroValue(t)
	}
	sk2.Destroy()
	if _, err := sk2.SignMessage(rand.Reader, []byte("x"), nil); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("destroyed Sign err = %v, want ErrKeyDestroyed", err)
	}
}

func checkUOVZeroValue(t *testing.T) {
	t.Helper()
	var zsk uov.PrivateKey
	var zpk uov.PublicKey
	if _, err := zsk.Seed(); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero-value UOV Seed err = %v", err)
	}
	if zpk.Bytes() != nil {
		t.Fatal("zero-value UOV pk returned non-nil Bytes")
	}
	if _, err := zsk.SignMessage(nil, []byte("x"), nil); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero-value Sign err = %v, want ErrInvalidKey", err)
	}
	if err := uov.Verify(&zpk, []byte("x"), nil, nil); !errors.Is(err, pqc.ErrInvalidKey) {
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

	pk2, err := uov.NewPublicKey(p, sk.PublicKey().Bytes())
	if err != nil || !pk2.Equal(sk.PublicKey()) {
		t.Fatalf("NewPublicKey round-trip: %v", err)
	}
	seed, err := sk.Seed()
	if err != nil {
		t.Fatalf("Seed: %v", err)
	}
	sk2, err := uov.NewPrivateKey(p, seed)
	if err != nil || !sk2.Equal(sk) {
		t.Fatalf("NewPrivateKey round-trip: %v", err)
	}
	t.Cleanup(sk2.Destroy)
	return sk, pk2, sk2
}

func checkUOVSignVerify(t *testing.T, p uov.Parameters, sk *uov.PrivateKey, pk *uov.PublicKey) {
	t.Helper()
	opts := &pqc.SignOptions{Context: "uov-ctx"}
	sig, err := sk.SignDeterministic([]byte("multivariate msg"), opts)
	if err != nil {
		t.Fatalf("SignDeterministic: %v", err)
	}
	if len(sig) != p.SignatureSize() {
		t.Fatalf("sig len = %d, want %d", len(sig), p.SignatureSize())
	}
	if err := uov.Verify(pk, []byte("multivariate msg"), sig, opts); err != nil {
		t.Fatalf("Verify failed: %v", err)
	}
	bad := append([]byte(nil), sig...)
	bad[0] ^= 0x01
	if err := uov.Verify(pk, []byte("multivariate msg"), bad, opts); !errors.Is(err, pqc.ErrInvalidSignature) {
		t.Fatalf("tampered sig err = %v, want ErrInvalidSignature", err)
	}
	if err := uov.Verify(pk, []byte("wrong msg"), sig, opts); !errors.Is(err, pqc.ErrInvalidSignature) {
		t.Fatalf("wrong msg err = %v, want ErrInvalidSignature", err)
	}
}

func TestUOVDeterministicKAT(t *testing.T) {
	p := uov.OVIp()
	digest, err := sigtest.ComputeSigTestVectorsSHA256("OV-Ip", p.PrivateKeySize(), 32, func(keySeed, msg []byte) ([]byte, []byte, error) {
		sk, err := uov.NewPrivateKey(p, keySeed)
		if err != nil {
			return nil, nil, err
		}
		defer sk.Destroy()
		sig, err := sk.SignDeterministic(msg, nil)
		if err != nil {
			return nil, nil, err
		}
		if err := uov.Verify(sk.PublicKey(), msg, sig, nil); err != nil {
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
