package mldsa

import (
	"errors"
	"runtime"
	"sync"
	"testing"
	"time"

	"gosuda.org/pqc"
)

type heldSignResult struct {
	sig []byte
	err error
}

func holdSigner(workers *sync.WaitGroup, sk *PrivateKey, req signCall, release <-chan struct{}) <-chan heldSignResult {
	started := make(chan struct{})
	result := make(chan heldSignResult, 1)
	workers.Go(func() {
		sk.mu.RLock()
		defer sk.mu.RUnlock()
		close(started)
		<-release
		sig, err := sk.signLocked(req, new([32]byte))
		result <- heldSignResult{sig, err}
	})
	<-started
	return result
}

func TestDestroyWaitsForBothSigners(t *testing.T) {
	sk, err := GenerateKey(MLDSA65())
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	sk.mu.RLock()
	material := sk.local
	sk.mu.RUnlock()
	pk := sk.PublicKey()
	msg := []byte("test")
	var workers sync.WaitGroup
	defer workers.Wait()
	good, bad := make(chan struct{}), make(chan struct{})
	finishGood := sync.OnceFunc(func() { close(good) })
	finishBad := sync.OnceFunc(func() { close(bad) })
	defer finishGood()
	defer finishBad()
	first := holdSigner(&workers, sk, signCall{input: msg, deterministic: true}, good)
	second := holdSigner(&workers, sk, signCall{input: msg, digest: true, ph: pqc.PreHashNone}, bad)
	done := make(chan struct{}, 2)
	destroy := func() { sk.Destroy(); done <- struct{}{} }
	workers.Go(destroy)
	workers.Go(destroy)
	waitForExclusiveAccess(t, &sk.mu)
	late := make(chan error, 1)
	workers.Go(func() { _, err := sk.Sign(msg); late <- err })
	finishGood()
	got := <-first
	if got.err != nil || pk.Verify(msg, got.sig) != nil {
		t.Fatal("original signing state was not preserved")
	}
	select {
	case <-done:
		t.Fatal("destroy returned while a signer held the key")
	default:
	}
	finishBad()
	if got := <-second; got.sig != nil || !errors.Is(got.err, pqc.ErrUnsupportedHash) {
		t.Fatalf("invalid digest: %v", got.err)
	}
	<-done
	<-done
	if err := <-late; !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("queued signature: %v", err)
	}
	if material != nil {
		assertZeroSlice(t, "raw", material.raw[:])
		assertZeroSlice(t, "expanded.key", material.expanded.key[:])
	}
}

// TryRLock success is conditional, so the static lock checker cannot pair it.
//
// +checklocksignore
func waitForExclusiveAccess(t *testing.T, mu *sync.RWMutex) {
	t.Helper()
	deadline := time.Now().Add(3 * time.Second)
	for mu.TryRLock() {
		mu.RUnlock()
		if time.Now().After(deadline) {
			t.Fatal("destroy did not enter the writer queue")
		}
		runtime.Gosched()
	}
}
