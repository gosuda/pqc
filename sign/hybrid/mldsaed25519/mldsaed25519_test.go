package mldsaed25519_test

import (
	"bytes"
	"crypto"
	"crypto/fips140"
	"crypto/rand"
	"errors"
	"strings"
	"sync"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/kemtest"
	"gosuda.org/pqc/sign/hybrid/mldsaed25519"
	"gosuda.org/pqc/sign/mldsa"
)

func TestCompositeMLDSA65Ed25519RoundTripAndTamper(t *testing.T) {
	sk, err := mldsaed25519.GenerateKey()
	if err != nil {
		t.Fatalf("GenerateKey: %v", err)
	}
	defer sk.Destroy()

	pkBytes, err := sk.PublicKey().ExportRaw()
	if err != nil {
		t.Fatal(err)
	}
	if len(pkBytes) != mldsaed25519.PublicKeySize {
		t.Fatalf("pk len = %d, want %d", len(pkBytes), mldsaed25519.PublicKeySize)
	}
	pk2, err := mldsaed25519.ImportPublicKey(pkBytes)
	if err != nil || !pk2.Equal(sk.PublicKey()) {
		t.Fatalf("ImportPublicKey round-trip failed: %v", err)
	}

	msg := []byte("lamps-composite-mldsa65-ed25519")
	opts := mldsaed25519.Options{Context: "comp-ctx"}
	sig, err := sk.SignWithOptions(msg, opts)
	if err != nil {
		t.Fatalf("SignWithOptions: %v", err)
	}
	if len(sig) != mldsaed25519.SignatureSize {
		t.Fatalf("sig len = %d, want %d", len(sig), mldsaed25519.SignatureSize)
	}
	if err := pk2.VerifyContext(msg, sig, opts.Context); err != nil {
		t.Fatalf("Verify failed: %v", err)
	}
	verifyCompositeTamperCases(t, compositeTamperCtx{sk: sk, pk: pk2, msg: msg, sig: sig, ctx: opts.Context})
}

type compositeTamperCtx struct {
	sk  *mldsaed25519.PrivateKey
	pk  *mldsaed25519.PublicKey
	msg []byte
	sig []byte
	ctx string
}

func verifyCompositeTamperCases(t *testing.T, tc compositeTamperCtx) {
	t.Helper()
	badPQ := append([]byte(nil), tc.sig...)
	badPQ[0] ^= 0x01
	if err := tc.pk.VerifyContext(tc.msg, badPQ, tc.ctx); !errors.Is(err, pqc.ErrInvalidSignature) {
		t.Fatalf("tampered ML-DSA half err = %v", err)
	}
	badEd := append([]byte(nil), tc.sig...)
	badEd[len(badEd)-1] ^= 0x01
	if err := tc.pk.VerifyContext(tc.msg, badEd, tc.ctx); !errors.Is(err, pqc.ErrInvalidSignature) {
		t.Fatalf("tampered Ed25519 half err = %v", err)
	}
	if err := tc.pk.VerifyContext(tc.msg, tc.sig, "other"); !errors.Is(err, pqc.ErrInvalidSignature) {
		t.Fatalf("wrong ctx err = %v", err)
	}
	signer := tc.sk.AsSigner()
	if _, err := signer.Sign(rand.Reader, tc.msg, &pqc.SignOptions{ExternalMu: true}); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("ExternalMu err = %v, want ErrInvalidInput", err)
	}
	if _, err := signer.Sign(rand.Reader, tc.msg, &pqc.SignOptions{PreHash: pqc.PreHashSHA256}); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("PreHash err = %v, want ErrInvalidInput", err)
	}
	if _, err := tc.sk.SignWithOptions(tc.msg, mldsaed25519.Options{Context: strings.Repeat("x", 256)}); !errors.Is(err, pqc.ErrContextTooLong) {
		t.Fatalf("long ctx err = %v, want ErrContextTooLong", err)
	}
}

func TestCompositeZeroKeyAndConcurrentDestroyEqual(t *testing.T) {
	verifyCompositeZeroKey(t)
	sk1, err := mldsaed25519.GenerateKey()
	if err != nil {
		t.Fatal(err)
	}
	seed1, err := sk1.ExportSeed()
	if err != nil {
		t.Fatal(err)
	}
	sk2, err := mldsaed25519.ImportSeed(seed1)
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
	if _, err := sk1.SignDeterministic([]byte("msg")); !errors.Is(err, pqc.ErrKeyDestroyed) {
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
	if _, err := zeroSK.ExportSeed(); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero ExportSeed err = %v", err)
	}
	if zeroSK.Equal(&zeroSK) {
		t.Fatal("zero PrivateKey returned unexpected equality")
	}
	zeroSK.Destroy()
	if _, err := zeroSK.SignDeterministic([]byte("msg")); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero PrivateKey.SignDeterministic err = %v, want ErrInvalidKey", err)
	}
	sk, err := mldsaed25519.GenerateKey()
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	var typedNilOpts *pqc.SignOptions
	sig, err := sk.AsSigner().Sign(rand.Reader, []byte("typed-nil"), typedNilOpts)
	if err != nil {
		t.Fatalf("Sign with typed-nil *pqc.SignOptions failed: %v", err)
	}
	if err := sk.PublicKey().Verify([]byte("typed-nil"), sig); err != nil {
		t.Fatalf("Verify signature made with typed-nil *pqc.SignOptions: %v", err)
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
	if _, err := sk.AsSigner().Sign(rand.Reader, []byte("msg"), badSignerOpts{}); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("unknown SignerOpts err = %v, want ErrInvalidInput", err)
	}
}

func TestSignerAdapterBorrowing(t *testing.T) {
	sk, err := mldsaed25519.GenerateKey()
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	signer := sk.AsSigner()
	msg := []byte("adapter message")
	opts := &pqc.SignOptions{Context: "adapter"}
	sig, err := signer.SignMessage(nil, msg, opts)
	if err != nil {
		t.Fatal(err)
	}
	if err := sk.PublicKey().VerifyContext(msg, sig, opts.Context); err != nil {
		t.Fatal(err)
	}
	r := bytes.NewReader([]byte("not system entropy"))
	if sig, err := signer.Sign(r, msg, opts); sig != nil || !errors.Is(err, pqc.ErrRandomSourceNotAllowed) || int64(r.Len()) != r.Size() {
		t.Fatalf("adapter with foreign reader: %d signature bytes, %v, %d unread", len(sig), err, r.Len())
	}
	sk.Destroy()
	if sig, err := signer.Sign(nil, msg, opts); sig != nil || !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("adapter after Destroy: %d signature bytes, %v", len(sig), err)
	}
}

type providerFunc func([]byte) error

func (f providerFunc) GenerateRandom(dst []byte) error { return f(dst) }

func TestCompositeEntropyFailure(t *testing.T) {
	unavailable := errors.New("entropy failed")
	fail := providerFunc(func(dst []byte) error {
		dst[0] = 1
		return unavailable
	})
	if sk, err := mldsaed25519.GenerateKeyWithRNG(fail); sk != nil || !matchesEntropyFailure(err, unavailable) {
		t.Fatalf("GenerateKeyWithRNG returned %v for failing provider", err)
	}
}

func matchesEntropyFailure(err, cause error) bool {
	if fips140.Enforced() {
		return errors.Is(err, pqc.ErrPolicyViolation)
	}
	return errors.Is(err, pqc.ErrEntropyUnavailable) && errors.Is(err, cause)
}

func TestProviderCanDestroyCompositeKey(t *testing.T) {
	sk, err := mldsaed25519.GenerateKey()
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	called := false
	provider := providerFunc(func(dst []byte) error {
		called = true
		sk.Destroy()
		clear(dst)
		return nil
	})
	want := pqc.ErrKeyDestroyed
	switch {
	case fips140.Enforced():
		want = pqc.ErrPolicyViolation
	case mldsa.MLDSA65().Support(pqc.OpImportSeed).Backend == pqc.BackendStandard:
		want = pqc.ErrUnsupportedSuite
	}
	sig, err := sk.SignWithOptions([]byte("message"), mldsaed25519.Options{RNG: provider})
	if sig != nil || !errors.Is(err, want) || called != errors.Is(want, pqc.ErrKeyDestroyed) {
		t.Fatalf("SignWithOptions: %d signature bytes, %v, provider called = %t; want %v", len(sig), err, called, want)
	}
}

func TestCompositeMetaDigest(t *testing.T) {
	got, err := kemtest.ComputeSigTestVectorsSHA256("COMPSIG-MLDSA65-Ed25519-SHA512", mldsaed25519.SeedSize, 32, func(seed, msg []byte) ([]byte, []byte, error) {
		sk, err := mldsaed25519.ImportSeed(seed)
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
		pk, err := sk.PublicKey().ExportRaw()
		return pk, sig, err
	})
	if err != nil {
		t.Fatalf("ComputeSigTestVectorsSHA256: %v", err)
	}
	if err := kemtest.VerifyMetaDigest("META.yml", got); err != nil {
		t.Fatal(err)
	}
}
