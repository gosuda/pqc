package authbox_test

import (
	"bytes"
	"crypto/fips140"
	"errors"
	"sync"
	"testing"
	"time"

	"gosuda.org/pqc"
	"gosuda.org/pqc/authbox"
	"gosuda.org/pqc/kem/mlkem"
)

type reentrantAuthStage struct {
	pqc.KEM
	onDecap func()
}

func (p reentrantAuthStage) ExpandPrivateKey(seed []byte) (pqc.KEMDecapsulator, error) {
	sk, err := p.KEM.ExpandPrivateKey(seed)
	if err != nil {
		return nil, err
	}
	return reentrantAuthKey{KEMDecapsulator: sk, onDecap: p.onDecap}, nil
}

type reentrantAuthKey struct {
	pqc.KEMDecapsulator
	onDecap func()
}

func (k reentrantAuthKey) Decapsulate(ciphertext []byte) ([]byte, error) {
	k.onDecap()
	return k.KEMDecapsulator.Decapsulate(ciphertext)
}

func TestAuthProviderCanDestroyRecipientDuringOpen(t *testing.T) {
	if fips140.Enforced() {
		t.Skip("strict mode does not run external providers")
	}
	var recipient *authbox.RecipientPrivateKey
	stage := reentrantAuthStage{KEM: mlkem.MLKEM1024(), onDecap: func() { recipient.Destroy() }}
	s, err := authbox.NewCascadedSuite(authbox.Default().ID(), stage)
	if err != nil {
		t.Fatal(err)
	}
	sender, err := s.GenerateSigningKey()
	if err != nil {
		t.Fatal(err)
	}
	defer sender.Destroy()
	recipient, err = s.GenerateRecipientKey()
	if err != nil {
		t.Fatal(err)
	}
	checkReentrantAuthOpen(t, sender, recipient)
}

func checkReentrantAuthOpen(t *testing.T, sender *authbox.SigningKey, recipient *authbox.RecipientPrivateKey) {
	t.Helper()
	msg := []byte("an open may finish using a private snapshot")
	ct, err := sender.SealTo(recipient.PublicKey(), msg, nil)
	if err != nil {
		recipient.Destroy()
		t.Fatal(err)
	}
	result := make(chan error, 1)
	var opens sync.WaitGroup
	opens.Go(func() {
		got, err := recipient.OpenFrom(sender.VerifyKey(), ct, nil)
		if err == nil && !bytes.Equal(got, msg) {
			err = errors.New("plaintext mismatch")
		}
		result <- err
	})
	select {
	case err := <-result:
		opens.Wait()
		defer recipient.Destroy()
		if err != nil {
			t.Fatal(err)
		}
	case <-time.After(2 * time.Second):
		t.Fatal("external decapsulator blocked while destroying the recipient")
	}
	if _, err := recipient.OpenFrom(sender.VerifyKey(), ct, nil); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("open after callback destroyed the recipient: %v", err)
	}
}
