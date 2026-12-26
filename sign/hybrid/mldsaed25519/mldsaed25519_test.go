package mldsaed25519_test

import (
	"crypto"
	"crypto/rand"
	"errors"
	"strings"
	"sync"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/kemtest"
	"gosuda.org/pqc/sign/hybrid/mldsaed25519"
)

func TestCompositeMLDSA65Ed25519RoundTripAndTamper(t *testing.T) {
	sk, err := mldsaed25519.GenerateKey()
	if err != nil {
		t.Fatalf("GenerateKey: %v", err)
	}
	defer sk.Destroy()

	var _ crypto.Signer = sk
	var _ crypto.MessageSigner = sk

	pkBytes := sk.PublicKey().Bytes()
	if len(pkBytes) != mldsaed25519.PublicKeySize {
		t.Fatalf("pk len = %d, want %d", len(pkBytes), mldsaed25519.PublicKeySize)
	}
	pk2, err := mldsaed25519.NewPublicKey(pkBytes)
	if err != nil || !pk2.Equal(sk.PublicKey()) {
		t.Fatalf("NewPublicKey round-trip failed: %v", err)
	}

	msg := []byte("lamps-composite-mldsa65-ed25519")
	opts := &pqc.SignOptions{Context: "comp-ctx"}
	sig, err := sk.SignMessage(rand.Reader, msg, opts)
	if err != nil {
		t.Fatalf("SignMessage: %v", err)
	}
	if len(sig) != mldsaed25519.SignatureSize {
		t.Fatalf("sig len = %d, want %d", len(sig), mldsaed25519.SignatureSize)
	}
	if err := mldsaed25519.Verify(pk2, msg, sig, opts); err != nil {
		t.Fatalf("Verify failed: %v", err)
	}
	verifyCompositeTamperCases(t, compositeTamperCtx{sk: sk, pk: pk2, msg: msg, sig: sig, opts: opts})
}

type compositeTamperCtx struct {
	sk   *mldsaed25519.PrivateKey
	pk   *mldsaed25519.PublicKey
	msg  []byte
	sig  []byte
	opts *pqc.SignOptions
}

func verifyCompositeTamperCases(t *testing.T, tc compositeTamperCtx) {
	t.Helper()
	badPQ := append([]byte(nil), tc.sig...)
	badPQ[0] ^= 0x01
	if err := mldsaed25519.Verify(tc.pk, tc.msg, badPQ, tc.opts); !errors.Is(err, pqc.ErrInvalidSignature) {
		t.Fatalf("tampered ML-DSA half err = %v", err)
	}
	badEd := append([]byte(nil), tc.sig...)
	badEd[len(badEd)-1] ^= 0x01
	if err := mldsaed25519.Verify(tc.pk, tc.msg, badEd, tc.opts); !errors.Is(err, pqc.ErrInvalidSignature) {
		t.Fatalf("tampered Ed25519 half err = %v", err)
	}
	if err := mldsaed25519.Verify(tc.pk, tc.msg, tc.sig, &pqc.SignOptions{Context: "other"}); !errors.Is(err, pqc.ErrInvalidSignature) {
		t.Fatalf("wrong ctx err = %v", err)
	}
	if _, err := tc.sk.Sign(rand.Reader, tc.msg, &pqc.SignOptions{ExternalMu: true}); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("ExternalMu err = %v, want ErrInvalidInput", err)
	}
	if _, err := tc.sk.Sign(rand.Reader, tc.msg, &pqc.SignOptions{PreHash: pqc.PreHashSHA256}); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("PreHash err = %v, want ErrInvalidInput", err)
	}
	if _, err := tc.sk.Sign(rand.Reader, tc.msg, &pqc.SignOptions{Context: strings.Repeat("x", 256)}); !errors.Is(err, pqc.ErrContextTooLong) {
		t.Fatalf("long ctx err = %v, want ErrContextTooLong", err)
	}
}

func TestCompositeZeroKeyAndConcurrentDestroyEqual(t *testing.T) {
	verifyCompositeZeroKey(t)
	sk1, err := mldsaed25519.GenerateKey()
	if err != nil {
		t.Fatal(err)
	}
	seed1, err := sk1.Seed()
	if err != nil {
		t.Fatal(err)
	}
	sk2, err := mldsaed25519.NewPrivateKey(seed1)
	if err != nil {
		t.Fatal(err)
	}
	if !sk1.Equal(sk2) {
		t.Fatal("identical composite seed keys not equal")
	}
	var wg sync.WaitGroup
	wg.Go(func() { _ = sk1.Equal(sk2) })
	wg.Go(func() { _ = sk2.Equal(sk1) })
	wg.Go(func() { sk1.Destroy(); sk1.Destroy() })
	wg.Wait()
	sk2.Destroy()
	if _, err := sk1.SignDeterministic([]byte("msg"), nil); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("destroyed SignDeterministic = %v, want ErrKeyDestroyed", err)
	}
}

func verifyCompositeZeroKey(t *testing.T) {
	t.Helper()
	var nilSK *mldsaed25519.PrivateKey
	var zeroSK mldsaed25519.PrivateKey
	if nilSK.Public() != nil || zeroSK.Public() != nil {
		t.Fatal("nil or zero PrivateKey.Public() returned non-nil interface")
	}
	if _, err := zeroSK.Seed(); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero Seed err = %v", err)
	}
	if zeroSK.Equal(&zeroSK) {
		t.Fatal("zero PrivateKey returned unexpected equality")
	}
	zeroSK.Destroy()
	if _, err := zeroSK.SignDeterministic([]byte("msg"), nil); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero PrivateKey.SignDeterministic err = %v, want ErrInvalidKey", err)
	}
	sk, err := mldsaed25519.GenerateKey()
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	var typedNilOpts *pqc.SignOptions
	sig, err := sk.Sign(rand.Reader, []byte("typed-nil"), typedNilOpts)
	if err != nil {
		t.Fatalf("Sign with typed-nil *pqc.SignOptions failed: %v", err)
	}
	if err := mldsaed25519.Verify(sk.PublicKey(), []byte("typed-nil"), sig, typedNilOpts); err != nil {
		t.Fatalf("Verify with typed-nil *pqc.SignOptions failed: %v", err)
	}
}

type badSignerOpts struct{}

func (badSignerOpts) HashFunc() crypto.Hash { return 0 }

func TestZeroValueAndNilSafety(t *testing.T) {
	verifyCompositeZeroKey(t)
	sk, err := mldsaed25519.GenerateKey()
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	if _, err := sk.Sign(rand.Reader, []byte("msg"), badSignerOpts{}); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("unknown SignerOpts err = %v, want ErrInvalidInput", err)
	}
}

func TestCompositeMetaDigest(t *testing.T) {
	got, err := kemtest.ComputeSigTestVectorsSHA256("COMPSIG-MLDSA65-Ed25519-SHA512", mldsaed25519.SeedSize, 32, func(seed, msg []byte) ([]byte, []byte, error) {
		sk, err := mldsaed25519.NewPrivateKey(seed)
		if err != nil {
			return nil, nil, err
		}
		defer sk.Destroy()
		sig, err := sk.SignDeterministic(msg, nil)
		if err != nil {
			return nil, nil, err
		}
		if err := mldsaed25519.Verify(sk.PublicKey(), msg, sig, nil); err != nil {
			return nil, nil, err
		}
		return sk.PublicKey().Bytes(), sig, nil
	})
	if err != nil {
		t.Fatalf("ComputeSigTestVectorsSHA256: %v", err)
	}
	if err := kemtest.VerifyMetaDigest("META.yml", got); err != nil {
		t.Fatal(err)
	}
}
