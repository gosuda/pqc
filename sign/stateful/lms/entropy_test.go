package lms_test

import (
	"bytes"
	"crypto/rand"
	"errors"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/sign/stateful"
	"gosuda.org/pqc/sign/stateful/lms"
	"gosuda.org/pqc/sign/stateful/statefultest"
)

type challengeProvider func([]byte) error

func (p challengeProvider) GenerateRandom(dst []byte) error { return p(dst) }

func TestLMSSigningProvider(t *testing.T) {
	key, store := newLMSChallengeKey(t)
	msg := []byte("firmware manifest")
	var missing challengeProvider
	if sig, err := key.SignWithOptions(msg, lms.Options{RNG: missing}); sig != nil || !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("sign with typed nil provider = %v, want ErrInvalidInput", err)
	}
	failure := errors.New("entropy provider failed")
	provider := challengeProvider(func(dst []byte) error {
		dst[0] = 1
		return failure
	})
	if sig, err := key.SignWithOptions(msg, lms.Options{RNG: provider}); sig != nil || !errors.Is(err, pqc.ErrEntropyUnavailable) || !errors.Is(err, failure) {
		t.Fatalf("failed provider result = %v, want ErrEntropyUnavailable wrapping provider error", err)
	}
	checkLMSIndex(t, key, store, 0)

	var challenge [32]byte
	provider = func(dst []byte) error {
		_, err := rand.Read(dst)
		copy(challenge[:], dst)
		return err
	}
	sig, err := key.SignContextWithOptions(t.Context(), msg, lms.Options{RNG: provider})
	if err != nil {
		t.Fatal(err)
	}
	if err := key.PublicKey().Verify(msg, sig); err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(sig[8:40], challenge[:]) {
		t.Fatal("signature did not use the provider's LMOTS challenge")
	}
	checkLMSIndex(t, key, store, 1)
}

func TestLMSSigningProviderDestroysKeyBeforeReservation(t *testing.T) {
	key, store := newLMSChallengeKey(t)
	provider := challengeProvider(func(dst []byte) error {
		key.Destroy()
		_, err := rand.Read(dst)
		return err
	})
	if sig, err := key.SignWithOptions(nil, lms.Options{RNG: provider}); sig != nil || !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("sign after provider destroyed key = %v, want ErrKeyDestroyed", err)
	}
	checkLMSIndex(t, key, store, 0)
}

func newLMSChallengeKey(t *testing.T) (*lms.PrivateKey, stateful.StateStore) {
	t.Helper()
	store := statefultest.NewMemStateStore()
	var wrapKey [stateful.WrapKeySize]byte
	_, _ = rand.Read(wrapKey[:])
	_, key, err := lms.GenerateKey(t.Context(), lms.LMSSHA256M32H5W8(), store, wrapKey[:])
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(key.Destroy)
	return key, store
}

func checkLMSIndex(t *testing.T, key *lms.PrivateKey, store stateful.StateStore, want uint64) {
	t.Helper()
	if next, _, err := store.Current(t.Context(), key.KeyID()); err != nil || next != want {
		t.Fatalf("next index = %d, err = %v, want %d", next, err, want)
	}
}
