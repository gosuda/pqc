package sigtest

import (
	"bytes"
	"crypto/fips140"
	"crypto/rand"
	"errors"
	"strings"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/rng"
)

type keyWithSeed interface {
	comparable
	ExportSeed() ([]byte, error)
	Destroy()
}

// CheckKeygenEntropy checks that explicit entropy is required, is used for the
// returned key, and cannot trigger a fallback after a partial failure.
func CheckKeygenEntropy[K keyWithSeed](t *testing.T, generate func(rng.Provider) (K, error)) {
	t.Helper()
	var zero K
	for _, provider := range []rng.Provider{nil, (*testProvider)(nil)} {
		if key, err := generate(provider); key != zero || !errors.Is(err, pqc.ErrInvalidInput) {
			t.Fatalf("GenerateKeyWithRNG(%T) returned a key or unexpected error: %v", provider, err)
		}
	}
	failure := errors.New("test entropy unavailable")
	provider := &testProvider{err: failure}
	if key, err := generate(provider); !provider.wantFailure(err, failure) || key != zero {
		t.Fatalf("failed GenerateKeyWithRNG: calls=%d, err=%v", provider.calls, err)
	}
	if !fips140.Enforced() {
		checkGeneratedSeed(t, generate)
	}
}

func checkGeneratedSeed[K keyWithSeed](t *testing.T, generate func(rng.Provider) (K, error)) {
	t.Helper()
	provider := &testProvider{}
	key, err := generate(provider)
	defer pqc.ClearBytes(provider.sample)
	if err != nil {
		t.Fatalf("GenerateKeyWithRNG: %v", err)
	}
	defer key.Destroy()
	seed, err := key.ExportSeed()
	defer pqc.ClearBytes(seed)
	if err != nil || provider.calls != 1 || !bytes.Equal(seed, provider.sample) {
		t.Fatalf("seed did not come from the provider: calls=%d, err=%v", provider.calls, err)
	}
}

// Signing supplies the operations needed to exercise the primitive entropy contract.
type Signing struct {
	Sign    func([]byte, string, rng.Provider) ([]byte, error)
	Verify  func([]byte, []byte, string) error
	Destroy func()
}

// CheckSigningEntropy checks validation, failure handling, and destruction during
// the provider callback. The callback must run without holding a key lock.
func CheckSigningEntropy(t *testing.T, ops Signing) {
	t.Helper()
	msg := []byte("provider signature")
	failure := errors.New("test entropy unavailable")
	provider := &testProvider{err: failure}
	if sig, err := ops.Sign(msg, "", (*testProvider)(nil)); sig != nil || !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("SignWithOptions with typed nil obtained a signature or unexpected error: %v", err)
	}
	if sig, err := ops.Sign(msg, strings.Repeat("x", pqc.MaxContextLength+1), provider); sig != nil || !errors.Is(err, pqc.ErrContextTooLong) || provider.calls != 0 {
		t.Fatalf("invalid context consumed entropy or returned an unexpected result: calls=%d, err=%v", provider.calls, err)
	}
	if sig, err := ops.Sign(msg, "", provider); sig != nil || !provider.wantFailure(err, failure) {
		t.Fatalf("failed SignWithOptions: calls=%d, err=%v", provider.calls, err)
	}
	if !fips140.Enforced() {
		checkSigningDestroy(t, ops, msg)
	}
}

func checkSigningDestroy(t *testing.T, ops Signing, msg []byte) {
	t.Helper()
	const ctx = "test/provider"
	provider := &testProvider{}
	sig, err := ops.Sign(msg, ctx, provider)
	pqc.ClearBytes(provider.sample)
	if err != nil || provider.calls != 1 {
		t.Fatalf("SignWithOptions: calls=%d, err=%v", provider.calls, err)
	}
	if err := ops.Verify(msg, sig, ctx); err != nil {
		t.Fatalf("provider signature failed verification: %v", err)
	}
	provider = &testProvider{onCall: ops.Destroy}
	sig, err = ops.Sign(msg, ctx, provider)
	pqc.ClearBytes(provider.sample)
	if sig != nil || !errors.Is(err, pqc.ErrKeyDestroyed) || provider.calls != 1 {
		t.Fatalf("signing after destruction during entropy callback: calls=%d, err=%v", provider.calls, err)
	}
}

type testProvider struct {
	err    error
	onCall func()
	sample []byte
	calls  int
}

func (p *testProvider) GenerateRandom(dst []byte) error {
	p.calls++
	if p.onCall != nil {
		p.onCall()
	}
	if p.err != nil {
		dst[0] = 1
		return p.err
	}
	if _, err := rand.Read(dst); err != nil {
		return err
	}
	p.sample = bytes.Clone(dst)
	return nil
}

func (p *testProvider) wantFailure(err, cause error) bool {
	if fips140.Enforced() {
		return p.calls == 0 && errors.Is(err, pqc.ErrPolicyViolation)
	}
	return p.calls == 1 && errors.Is(err, pqc.ErrEntropyUnavailable) && errors.Is(err, cause)
}

// CheckSupport verifies the advertised local operations and rejects OpUnknown.
func CheckSupport(t *testing.T, support func(pqc.Operation) pqc.OperationSupport, ops ...pqc.Operation) {
	t.Helper()
	for _, op := range ops {
		if got := support(op); !got.Allowed || got.Backend != pqc.BackendLocal || got.Reason != nil {
			t.Fatalf("Support(%d): %+v", op, got)
		}
	}
	if got := support(pqc.OpUnknown); got.Allowed || !errors.Is(got.Reason, pqc.ErrUnsupportedSuite) {
		t.Fatalf("Support(OpUnknown): %+v", got)
	}
}
