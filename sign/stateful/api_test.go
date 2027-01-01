package stateful_test

import (
	"context"
	"crypto"
	"crypto/fips140"
	"crypto/rand"
	"errors"
	"os"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/rng"
	"gosuda.org/pqc/sign/stateful"
	"gosuda.org/pqc/sign/stateful/lms"
	"gosuda.org/pqc/sign/stateful/statefultest"
	"gosuda.org/pqc/sign/stateful/xmss"
)

type providerFunc func([]byte) error

func (f providerFunc) GenerateRandom(dst []byte) error { return f(dst) }

func randomProvider(dst []byte) error {
	_, err := rand.Read(dst)
	return err
}

type signerKey interface {
	AsSigner() crypto.MessageSigner
	Support(pqc.Operation) pqc.OperationSupport
	Destroy()
	KeyID() [32]byte
}

type generatedSigner struct {
	key    signerKey
	verify func([]byte, []byte) error
}

func lmsKeygen(ctx context.Context, store stateful.StateStore, wrapKey []byte, provider rng.Provider) ([]byte, generatedSigner, error) {
	blob, key, err := lms.LMSSHA256M32H5W8().GenerateKeyWithRNG(ctx, store, wrapKey, provider)
	if key == nil {
		return blob, generatedSigner{}, err
	}
	return blob, generatedSigner{key: key, verify: key.PublicKey().Verify}, err
}

func xmssKeygen(ctx context.Context, store stateful.StateStore, wrapKey []byte, provider rng.Provider) ([]byte, generatedSigner, error) {
	blob, key, err := xmss.XMSSMTSHA2_20_4_256().GenerateKeyWithRNG(ctx, store, wrapKey, provider)
	if key == nil {
		return blob, generatedSigner{}, err
	}
	return blob, generatedSigner{key: key, verify: key.PublicKey().Verify}, err
}

type statefulKeygen func(context.Context, stateful.StateStore, []byte, rng.Provider) ([]byte, generatedSigner, error)

func TestStatefulProviderAndAdapter(t *testing.T) {
	for name, generate := range map[string]statefulKeygen{"LMS": lmsKeygen, "XMSS": xmssKeygen} {
		t.Run(name, func(t *testing.T) {
			t.Run("keygen_rejection", func(t *testing.T) { checkKeygenRejection(t, generate) })
			if !fips140.Enforced() {
				t.Run("adapter", func(t *testing.T) { checkAdapter(t, generate) })
			}
		})
	}
}

func checkKeygenRejection(t *testing.T, generate statefulKeygen) {
	t.Helper()
	dir := t.TempDir()
	store, err := stateful.NewFileStateStore(dir)
	if err != nil {
		t.Fatal(err)
	}
	var wrapKey [stateful.WrapKeySize]byte
	failure := errors.New("provider failed")
	requests := 0
	provider := providerFunc(func(dst []byte) error {
		requests++
		dst[0] = 1
		return failure
	})
	blob, result, err := generate(t.Context(), store, wrapKey[:], provider)
	if blob != nil || result.key != nil {
		t.Fatal("refused generation returned key material")
	}
	checkProviderError(t, err, requests, failure)
	if entries, err := os.ReadDir(dir); err != nil || len(entries) != 0 {
		t.Fatalf("refused generation changed the store: entries = %v, err = %v", entries, err)
	}
}

func checkProviderError(t *testing.T, err error, requests int, cause error) {
	t.Helper()
	if fips140.Enforced() {
		if !errors.Is(err, pqc.ErrPolicyViolation) || requests != 0 {
			t.Fatalf("strict generation = %v, provider requests = %d", err, requests)
		}
	} else if !errors.Is(err, pqc.ErrEntropyUnavailable) || !errors.Is(err, cause) || requests != 1 {
		t.Fatalf("provider failure = %v, requests = %d", err, requests)
	}
}

type rejectedReader struct{ calls int }

func (r *rejectedReader) Read([]byte) (int, error) {
	r.calls++
	return 0, errors.New("unexpected RNG read")
}

func checkAdapter(t *testing.T, generate statefulKeygen) {
	t.Helper()
	store := statefultest.NewMemStateStore()
	var wrapKey [stateful.WrapKeySize]byte
	_, _ = rand.Read(wrapKey[:])
	_, result, err := generate(t.Context(), store, wrapKey[:], providerFunc(randomProvider))
	if err != nil {
		t.Fatal(err)
	}
	key := result.key
	defer key.Destroy()
	signer := key.AsSigner()
	msg := []byte("firmware manifest")
	if got := key.Support(pqc.OpSign); got != (pqc.OperationSupport{Allowed: true, Backend: pqc.BackendLocal}) {
		t.Fatalf("live signing support = %+v", got)
	}
	checkRandomRejection(t, signer, msg)
	checkNextIndex(t, store, key.KeyID(), 0)
	checkAdapterSignatures(t, signer, msg, result.verify)
	key.Destroy()
	if sig, err := signer.SignMessage(nil, msg, nil); sig != nil || !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("adapter after destruction: %v", err)
	}
	if got := key.Support(pqc.OpSign); got.Allowed || !errors.Is(got.Reason, pqc.ErrKeyDestroyed) {
		t.Fatalf("destroyed signing support = %+v", got)
	}
	checkNextIndex(t, store, key.KeyID(), 2)
}

func checkAdapterSignatures(t *testing.T, signer crypto.MessageSigner, msg []byte, verify func([]byte, []byte) error) {
	t.Helper()
	for _, sign := range []func([]byte) ([]byte, error){
		func(msg []byte) ([]byte, error) { return signer.Sign(rand.Reader, msg, crypto.Hash(0)) },
		func(msg []byte) ([]byte, error) { return signer.SignMessage(nil, msg, nil) },
	} {
		sig, err := sign(msg)
		if err != nil {
			t.Fatal(err)
		}
		if err := verify(msg, sig); err != nil {
			t.Fatal(err)
		}
	}
}

func checkRandomRejection(t *testing.T, signer crypto.MessageSigner, msg []byte) {
	t.Helper()
	var reader rejectedReader
	if sig, err := signer.Sign(&reader, msg, nil); sig != nil || !errors.Is(err, pqc.ErrRandomSourceNotAllowed) {
		t.Errorf("Sign with custom reader = %v, want ErrRandomSourceNotAllowed", err)
	}
	if sig, err := signer.SignMessage(&reader, msg, nil); sig != nil || !errors.Is(err, pqc.ErrRandomSourceNotAllowed) {
		t.Errorf("SignMessage with custom reader = %v, want ErrRandomSourceNotAllowed", err)
	}
	if reader.calls != 0 {
		t.Errorf("adapter read from rejected reader %d times", reader.calls)
	}
}

func checkNextIndex(t *testing.T, store stateful.StateStore, keyID [32]byte, want uint64) {
	t.Helper()
	if next, _, err := store.Current(t.Context(), keyID); err != nil || next != want {
		t.Fatalf("next index = %d, err = %v, want %d", next, err, want)
	}
}
