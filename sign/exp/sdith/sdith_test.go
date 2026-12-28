package sdith_test

import (
	"crypto"
	"crypto/rand"
	"errors"
	"fmt"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/sign/exp/internal/sigtest"
	"gosuda.org/pqc/sign/exp/sdith"
)

var (
	_ crypto.Signer        = (*sdith.PrivateKey)(nil)
	_ crypto.MessageSigner = (*sdith.PrivateKey)(nil)
)

func ExampleGenerateKey() {
	sk, err := sdith.GenerateKey(sdith.SDitHL1GF256())
	if err != nil {
		panic(err)
	}
	defer sk.Destroy()

	sig, err := sk.SignMessage(rand.Reader, []byte("sdith message"), nil)
	if err != nil {
		panic(err)
	}
	fmt.Println(sdith.Verify(sk.PublicKey(), []byte("sdith message"), sig, nil) == nil)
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
		sigtest.CheckSignerContract(t, sk, func(msg, sig []byte, opts *pqc.SignOptions) error {
			return sdith.Verify(pk2, msg, sig, opts)
		})
		checkSDitHZeroValue(t)
	}
	sk2.Destroy()
	if _, err := sk2.SignMessage(rand.Reader, []byte("x"), nil); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("destroyed Sign err = %v, want ErrKeyDestroyed", err)
	}
}

func checkSDitHZeroValue(t *testing.T) {
	t.Helper()
	var zsk sdith.PrivateKey
	var zpk sdith.PublicKey
	if _, err := zsk.Seed(); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero-value SDitH Seed err = %v", err)
	}
	if zpk.Bytes() != nil {
		t.Fatal("zero-value SDitH pk returned non-nil Bytes")
	}
	if _, err := zsk.SignMessage(nil, []byte("x"), nil); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero-value Sign err = %v, want ErrInvalidKey", err)
	}
	if err := sdith.Verify(&zpk, []byte("x"), nil, nil); !errors.Is(err, pqc.ErrInvalidKey) {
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

	pk2, err := sdith.NewPublicKey(p, sk.PublicKey().Bytes())
	if err != nil || !pk2.Equal(sk.PublicKey()) {
		t.Fatalf("NewPublicKey round-trip: %v", err)
	}
	seed, err := sk.Seed()
	if err != nil {
		t.Fatalf("Seed: %v", err)
	}
	sk2, err := sdith.NewPrivateKey(p, seed)
	if err != nil || !sk2.Equal(sk) {
		t.Fatalf("NewPrivateKey round-trip: %v", err)
	}
	t.Cleanup(sk2.Destroy)
	return sk, pk2, sk2
}

func checkSDitHSignVerify(t *testing.T, p sdith.Parameters, sk *sdith.PrivateKey, pk *sdith.PublicKey) {
	t.Helper()
	opts := &pqc.SignOptions{Context: "sdith-ctx"}
	sig, err := sk.SignDeterministic([]byte("syndrome decoding zk proof"), opts)
	if err != nil {
		t.Fatalf("SignDeterministic: %v", err)
	}
	if len(sig) != p.SignatureSize() {
		t.Fatalf("sig len = %d, want %d", len(sig), p.SignatureSize())
	}
	if err := sdith.Verify(pk, []byte("syndrome decoding zk proof"), sig, opts); err != nil {
		t.Fatalf("Verify failed: %v", err)
	}
	bad := append([]byte(nil), sig...)
	bad[len(bad)-1] ^= 0x40
	if err := sdith.Verify(pk, []byte("syndrome decoding zk proof"), bad, opts); !errors.Is(err, pqc.ErrInvalidSignature) {
		t.Fatalf("tampered sig err = %v, want ErrInvalidSignature", err)
	}
	if err := sdith.Verify(pk, []byte("wrong msg"), sig, opts); !errors.Is(err, pqc.ErrInvalidSignature) {
		t.Fatalf("wrong msg err = %v, want ErrInvalidSignature", err)
	}
}

func TestSDitHDeterministicKAT(t *testing.T) {
	p := sdith.SDitHL1GF256()
	digest, err := sigtest.ComputeSigTestVectorsSHA256("SDitH-L1-GF256", p.PrivateKeySize(), 32, func(keySeed, msg []byte) ([]byte, []byte, error) {
		sk, err := sdith.NewPrivateKey(p, keySeed)
		if err != nil {
			return nil, nil, err
		}
		defer sk.Destroy()
		sig, err := sk.SignDeterministic(msg, nil)
		if err != nil {
			return nil, nil, err
		}
		if err := sdith.Verify(sk.PublicKey(), msg, sig, nil); err != nil {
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
