package mldsa_test

import (
	"bytes"
	"crypto/fips140"
	"crypto/rand"
	"errors"
	"io"
	"strings"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/sign/mldsa"
)

type entropyFunc func([]byte) error

func (f entropyFunc) GenerateRandom(dst []byte) error { return f(dst) }

func TestMLDSAEntropyFailure(t *testing.T) {
	p := mldsa.MLDSA44()
	sk := testSigningKey(t)
	cause := errors.New("entropy source disconnected")
	calls := 0
	provider := entropyFunc(func(dst []byte) error {
		calls++
		if len(dst) != p.SeedSize() {
			t.Fatalf("requested %d random bytes, want %d", len(dst), p.SeedSize())
		}
		dst[0] = 0xe1
		return cause
	})
	key, err := mldsa.GenerateKeyWithRNG(p, provider)
	assertMLDSAEntropyFailure(t, entropyFailure{
		produced: key != nil, err: err, calls: calls, cause: cause,
	}, pqc.BackendLocal)

	calls = 0
	sig, err := sk.SignWithOptions(nil, mldsa.Options{RNG: provider})
	assertMLDSAEntropyFailure(t, entropyFailure{
		produced: sig != nil, err: err, calls: calls, cause: cause,
	}, sk.Support(pqc.OpSign).Backend)
}

type entropyFailure struct {
	produced bool
	calls    int
	err      error
	cause    error
}

func assertMLDSAEntropyFailure(t *testing.T, got entropyFailure, backend pqc.Backend) {
	t.Helper()
	want := pqc.ErrEntropyUnavailable
	switch {
	case fips140.Enforced():
		want = pqc.ErrPolicyViolation
	case backend == pqc.BackendStandard:
		want = pqc.ErrUnsupportedSuite
	}
	if got.produced || !errors.Is(got.err, want) {
		t.Fatalf("produced result=%t, error=%v, want %v", got.produced, got.err, want)
	}
	if errors.Is(want, pqc.ErrEntropyUnavailable) {
		if got.calls != 1 || !errors.Is(got.err, got.cause) {
			t.Fatalf("provider failure: calls=%d, error=%v", got.calls, got.err)
		}
	} else if got.calls != 0 {
		t.Fatalf("provider called %d times after rejection", got.calls)
	}
}

func TestMLDSAEntropySuccess(t *testing.T) {
	if fips140.Enforced() {
		t.Skip("strict policy rejects explicit entropy providers")
	}
	var supplied [mldsa.SeedSize]byte
	defer clear(supplied[:])
	p := mldsa.MLDSA44()
	sk, err := mldsa.GenerateKeyWithRNG(p, entropyFunc(func(dst []byte) error {
		_, err := rand.Read(dst)
		copy(supplied[:], dst)
		return err
	}))
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	seed, err := sk.ExportSeed()
	if err != nil || !bytes.Equal(seed, supplied[:]) {
		t.Fatalf("key generation did not retain the provider's seed: %v", err)
	}
	clear(seed)
	if sk.Support(pqc.OpSign).Backend == pqc.BackendLocal {
		verifyProviderSignature(t, sk)
	}
}

func verifyProviderSignature(t *testing.T, sk *mldsa.PrivateKey) {
	t.Helper()
	called := false
	opts := mldsa.Options{Context: "provider-context", RNG: entropyFunc(func(dst []byte) error {
		called = true
		_, err := rand.Read(dst)
		return err
	})}
	msg := []byte("provider signature")
	sig, err := sk.SignWithOptions(msg, opts)
	if err != nil || !called {
		t.Fatalf("provided entropy was not used: %v", err)
	}
	if err := sk.PublicKey().VerifyContext(msg, sig, opts.Context); err != nil {
		t.Fatal(err)
	}
}

func TestMLDSAValidateBeforeEntropy(t *testing.T) {
	sk := testSigningKey(t)
	var typedNil entropyFunc
	if _, err := mldsa.GenerateKeyWithRNG(sk.Parameters(), nil); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("nil required provider: %v", err)
	}
	if _, err := mldsa.GenerateKeyWithRNG(sk.Parameters(), typedNil); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("typed-nil key-generation provider: %v", err)
	}
	if _, err := sk.SignWithOptions(nil, mldsa.Options{RNG: typedNil}); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("typed-nil signing provider: %v", err)
	}
	provider := entropyFunc(func([]byte) error { t.Fatal("entropy requested for invalid input"); return nil })
	ctx := strings.Repeat("é", 128)
	if _, err := sk.SignWithOptions(nil, mldsa.Options{Context: ctx, RNG: provider}); !errors.Is(err, pqc.ErrContextTooLong) {
		t.Fatalf("256-byte context: %v", err)
	}
	if _, err := sk.SignDeterministicWithOptions(nil, mldsa.Options{RNG: provider}); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("RNG on deterministic sign: %v", err)
	}
	if _, err := sk.SignExternalMuWithOptions(make([]byte, mldsa.MuSize), mldsa.Options{Context: "not allowed", RNG: provider}); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("context on external representative: %v", err)
	}
	if _, err := sk.SignDigestWithOptions(pqc.Digest{}, mldsa.Options{RNG: provider}); !errors.Is(err, pqc.ErrUnsupportedHash) {
		t.Fatalf("zero digest: %v", err)
	}
}

func TestMLDSAProviderCanDestroyKey(t *testing.T) {
	sk := testSigningKey(t)
	if sk.Support(pqc.OpSign).Backend == pqc.BackendStandard || fips140.Enforced() {
		t.Skip("this signing path rejects explicit providers")
	}
	// The provider is allowed to call methods on the key. The use of the key
	// after it returns must fail, rather than proceeding with stale state.
	provider := entropyFunc(func(dst []byte) error {
		sk.Destroy()
		_, err := rand.Read(dst)
		return err
	})
	if sig, err := sk.SignWithOptions(nil, mldsa.Options{RNG: provider}); sig != nil || !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("provider destroyed key: signature returned=%t, error=%v", sig != nil, err)
	}
}

func TestMLDSAAdapterBorrowsKeyAndRejectsReaders(t *testing.T) {
	sk := testSigningKey(t)
	signer := sk.AsSigner()
	reader := bytes.NewReader(make([]byte, 64))
	if _, err := signer.Sign(reader, nil, nil); !errors.Is(err, pqc.ErrRandomSourceNotAllowed) || reader.Len() != 64 {
		t.Fatalf("non-default reader: %v (remaining %d)", err, reader.Len())
	}
	if _, err := signer.SignMessage(nonComparableReader{}, nil, nil); !errors.Is(err, pqc.ErrRandomSourceNotAllowed) {
		t.Fatalf("non-comparable reader: %v", err)
	}
	msg := []byte("adapter message")
	ctx := strings.Repeat("\xff", pqc.MaxContextLength)
	sig, err := signer.SignMessage(nil, msg, &pqc.SignOptions{Context: ctx})
	if err != nil {
		t.Fatal(err)
	}
	sk.Destroy()
	pk := signer.Public().(*mldsa.PublicKey)
	if err := pk.VerifyContext(msg, sig, ctx); err != nil {
		t.Fatalf("public key after signing key destruction: %v", err)
	}
	if _, err := signer.Sign(nil, msg, nil); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("adapter after key destruction: %v", err)
	}
}

type nonComparableReader []byte

func (nonComparableReader) Read([]byte) (int, error) { return 0, io.ErrUnexpectedEOF }

func TestMLDSASeedAndRawOwnership(t *testing.T) {
	p := mldsa.MLDSA44()
	sk := testSigningKey(t)
	seed, err := sk.ExportSeed()
	if err != nil {
		t.Fatal(err)
	}
	imported, err := p.ImportSeed(seed)
	if err != nil {
		t.Fatal(err)
	}
	defer imported.Destroy()

	seed[0] ^= 0xff
	if !sk.Equal(imported) {
		t.Fatal("mutating seed bytes changed a key")
	}
	raw := mustExportRaw(t, sk.PublicKey())
	pk, err := p.ImportPublicKey(raw)
	if err != nil {
		t.Fatal(err)
	}
	raw[0] ^= 0xff
	if !pk.Equal(sk.PublicKey()) {
		t.Fatal("mutating raw bytes changed a public key")
	}
}

func TestMLDSASupportAfterDestroy(t *testing.T) {
	sk := testSigningKey(t)
	signer := sk.AsSigner()
	if support := sk.Support(pqc.OpUnknown); support.Allowed || !errors.Is(support.Reason, pqc.ErrUnsupportedSuite) {
		t.Fatalf("unknown signing operation: %+v", support)
	}
	sk.Destroy()
	checks := []struct {
		op   pqc.Operation
		call func() ([]byte, error)
	}{
		{pqc.OpExportSeed, sk.ExportSeed},
		{pqc.OpExportExpanded, sk.ExportExpanded},
		{pqc.OpSign, func() ([]byte, error) { return signer.Sign(nil, nil, nil) }},
		{pqc.OpSignDeterministic, func() ([]byte, error) { return sk.SignDeterministic(nil) }},
		{pqc.OpSignDigest, func() ([]byte, error) { return sk.SignDigest(pqc.Digest{}) }},
		{pqc.OpSignExternalMu, func() ([]byte, error) { return sk.SignExternalMu(nil) }},
	}
	for _, check := range checks {
		support := sk.Support(check.op)
		result, err := check.call()
		if support.Allowed || !errors.Is(support.Reason, pqc.ErrKeyDestroyed) || result != nil || !errors.Is(err, support.Reason) {
			t.Errorf("destroyed operation %d: support=%+v, result returned=%t, error=%v", check.op, support, result != nil, err)
		}
	}
}

func testSigningKey(t testing.TB) *mldsa.PrivateKey {
	t.Helper()
	sk, err := mldsa.GenerateKey(mldsa.MLDSA44())
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(sk.Destroy)
	return sk
}
