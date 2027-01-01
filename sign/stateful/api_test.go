package stateful_test

import (
	"context"
	"crypto"
	"crypto/fips140"
	"crypto/rand"
	"errors"
	"os"
	"testing"
	"time"

	"gosuda.org/pqc"
	"gosuda.org/pqc/rng"
	"gosuda.org/pqc/sign/stateful"
	"gosuda.org/pqc/sign/stateful/internal/statecore"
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

type openKeyArgs struct {
	ctx     context.Context
	store   stateful.StateStore
	blob    []byte
	wrapKey []byte
}

type statefulKeyPointer interface {
	*lms.PrivateKey | *xmss.PrivateKey
	Destroy()
}

type statefulOpen[K statefulKeyPointer] func(context.Context, []byte, stateful.StateStore, []byte) (K, error)

func TestStatefulOpenRejection(t *testing.T) {
	if fips140.Enforced() {
		t.Skip("requires stateful key generation")
	}
	t.Run("LMS", func(t *testing.T) {
		checkOpenRejection(t, lmsKeygen, lms.OpenPrivateKey, statecore.SchemeLMS)
	})
	t.Run("XMSS", func(t *testing.T) {
		checkOpenRejection(t, xmssKeygen, xmss.OpenPrivateKey, statecore.SchemeXMSS)
	})
}

func checkOpenRejection[K statefulKeyPointer](t *testing.T, generate statefulKeygen, open statefulOpen[K], scheme uint16) {
	t.Helper()
	var wrapKey [stateful.WrapKeySize]byte
	_, _ = rand.Read(wrapKey[:])
	ctx := t.Context()
	store := statefultest.NewMemStateStore()
	blob, result, err := generate(ctx, store, wrapKey[:], providerFunc(randomProvider))
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(result.key.Destroy)
	empty := statefultest.NewMemStateStore()
	checkOpenError(t, open, openKeyArgs{ctx: ctx, store: empty, blob: blob, wrapKey: wrapKey[:]}, pqc.ErrStateNotFound)

	cancelled, cancel := context.WithCancel(ctx)
	cancel()
	checkOpenError(t, open, openKeyArgs{ctx: cancelled, store: store, wrapKey: wrapKey[:]}, context.Canceled)
	checkMismatchedKeyID(t, open, openKeyArgs{ctx: ctx, store: store, blob: blob, wrapKey: wrapKey[:]}, scheme)
}

func checkMismatchedKeyID[K statefulKeyPointer](t *testing.T, open statefulOpen[K], args openKeyArgs, scheme uint16) {
	t.Helper()
	paramID, wrongID, plaintext, err := statecore.OpenKeyBlob(args.blob, args.wrapKey, scheme)
	if err != nil {
		t.Fatal(err)
	}
	defer pqc.ClearBytes(plaintext)
	wrongID[0] ^= 1
	if err := args.store.Init(args.ctx, wrongID, 0, 2); err != nil {
		t.Fatal(err)
	}
	lease, epoch, err := args.store.AcquireLease(args.ctx, wrongID, time.Hour)
	if err != nil {
		t.Fatal(err)
	}
	args.blob, err = statecore.SealKeyBlob(args.wrapKey, statecore.BlobHeader{
		SchemeID: scheme, ParamID: paramID, KeyID: wrongID,
	}, plaintext)
	if err != nil {
		t.Fatal(err)
	}
	checkOpenError(t, open, args, pqc.ErrInvalidKey)
	got, err := args.store.Reserve(args.ctx, wrongID, lease, 1)
	if err != nil || got != (stateful.Reservation{Start: 0, Count: 1, Epoch: epoch}) {
		t.Fatalf("OpenPrivateKey with mismatched KeyID changed the lease or index: %+v, %v", got, err)
	}
}

func checkOpenError[K statefulKeyPointer](t *testing.T, open statefulOpen[K], args openKeyArgs, want error) {
	t.Helper()
	key, err := open(args.ctx, args.blob, args.store, args.wrapKey)
	if key != nil {
		key.Destroy()
		t.Errorf("failed OpenPrivateKey returned a live key")
	}
	if !errors.Is(err, want) {
		t.Fatalf("OpenPrivateKey error = %v, want %v", err, want)
	}
}

type reservationRecorder struct {
	stateful.StateStore
	counts []uint64
	err    error
}

func (s *reservationRecorder) Reserve(ctx context.Context, keyID [32]byte, lease [16]byte, count uint64) (stateful.Reservation, error) {
	s.counts = append(s.counts, count)
	if s.err != nil {
		return stateful.Reservation{}, s.err
	}
	return s.StateStore.Reserve(ctx, keyID, lease, count)
}

func newLMSProviderKey(t *testing.T) (*lms.PrivateKey, *reservationRecorder) {
	t.Helper()
	store := &reservationRecorder{StateStore: statefultest.NewMemStateStore()}
	var wrapKey [stateful.WrapKeySize]byte
	_, _ = rand.Read(wrapKey[:])
	_, key, err := lms.GenerateKey(t.Context(), lms.LMSSHA256M32H5W8(), store, wrapKey[:])
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(key.Destroy)
	return key, store
}

func TestLMSSigningProviderPreflight(t *testing.T) {
	key, store := newLMSProviderKey(t)
	providerCalls := 0
	opts := lms.Options{RNG: providerFunc(func(dst []byte) error {
		providerCalls++
		return randomProvider(dst)
	})}

	ctx, cancel := context.WithCancel(t.Context())
	cancel()
	if sig, err := key.SignContextWithOptions(ctx, nil, opts); sig != nil || !errors.Is(err, context.Canceled) {
		t.Errorf("cancelled signing = %v, want context.Canceled", err)
	}
	key.Destroy()
	if sig, err := key.SignContextWithOptions(t.Context(), nil, opts); sig != nil || !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Errorf("destroyed signing = %v, want ErrKeyDestroyed", err)
	}
	if providerCalls != 0 || len(store.counts) != 0 {
		t.Errorf("refused signing requested entropy %d times and Reserve counts %v", providerCalls, store.counts)
	}
	checkNextIndex(t, store, key.KeyID(), 0)
}

func TestLMSSigningProviderReservationCounts(t *testing.T) {
	key, store := newLMSProviderKey(t)
	failure := errors.New("injected provider failure")
	msg := []byte("release manifest")
	calls := 0
	providerErr := failure
	opts := lms.Options{RNG: providerFunc(func(dst []byte) error {
		calls++
		if providerErr != nil {
			return providerErr
		}
		return randomProvider(dst)
	})}
	if sig, err := key.SignWithOptions(msg, opts); sig != nil || !errors.Is(err, pqc.ErrEntropyUnavailable) || !errors.Is(err, failure) {
		t.Errorf("provider failure = %v, want ErrEntropyUnavailable wrapping provider failure", err)
	}
	store.checkSigningCounts(t, calls, 1, 0)
	checkNextIndex(t, store, key.KeyID(), 0)

	providerErr = nil
	checkLMSReserveFailure(t, key, store, opts)
	store.checkSigningCounts(t, calls, 2, 1)
	checkNextIndex(t, store, key.KeyID(), 0)

	sig, err := key.SignWithOptions(msg, opts)
	if err != nil {
		t.Fatal(err)
	}
	if err := key.PublicKey().Verify(msg, sig); err != nil {
		t.Fatal(err)
	}
	store.checkSigningCounts(t, calls, 3, 2)
	checkNextIndex(t, store, key.KeyID(), 1)
}

func checkLMSReserveFailure(t *testing.T, key *lms.PrivateKey, store *reservationRecorder, opts lms.Options) {
	t.Helper()
	store.err = errors.New("injected reservation failure")
	if sig, err := key.SignWithOptions(nil, opts); sig != nil || !errors.Is(err, store.err) {
		t.Errorf("reserve failure = %v, want store error", err)
	}
	store.err = nil
}

func (s *reservationRecorder) checkSigningCounts(t *testing.T, providerCalls, wantCalls, wantReserves int) {
	t.Helper()
	if providerCalls != wantCalls || len(s.counts) != wantReserves {
		t.Errorf("got %d provider calls and Reserve counts %v, want %d calls and %d reservations", providerCalls, s.counts, wantCalls, wantReserves)
	}
	for _, count := range s.counts {
		if count != 1 {
			t.Errorf("Reserve count = %d, want 1", count)
		}
	}
}

func checkNextIndex(t *testing.T, store stateful.StateStore, keyID [32]byte, want uint64) {
	t.Helper()
	if next, _, err := store.Current(t.Context(), keyID); err != nil || next != want {
		t.Fatalf("next index = %d, err = %v, want %d", next, err, want)
	}
}
