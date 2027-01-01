package mlkem

import (
	"bytes"
	"crypto/fips140"
	"errors"
	"runtime"
	"sync"
	"testing"
	"time"

	"gosuda.org/pqc"
)

func TestMLKEMDestroyWaitsForReaders(t *testing.T) {
	sk, err := GenerateKey(MLKEM512())
	if fips140.Enforced() {
		if sk != nil || !errors.Is(err, pqc.ErrPolicyViolation) {
			t.Fatalf("strict local key creation: %v", err)
		}
		return
	}
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	ss, ct, err := sk.PublicKey().Encapsulate()
	if err != nil {
		t.Fatal(err)
	}
	var workers sync.WaitGroup
	defer workers.Wait()
	first, second := holdMLKEMReader(&workers, sk, ct), holdMLKEMReader(&workers, sk, ct)
	defer first.release()
	defer second.release()
	destroyed1, destroyed2 := destroyMLKEMConcurrently(&workers, sk), destroyMLKEMConcurrently(&workers, sk)
	waitForMLKEMWriter(t, sk, destroyed1, destroyed2)
	first.release()
	got := <-first.secret
	if !bytes.Equal(got[:], ss) {
		t.Fatal("active reader failed to decapsulate")
	}
	requireMLKEMDestroyPending(t, destroyed1, destroyed2)
	second.release()
	<-second.secret
	<-destroyed1
	<-destroyed2
	if _, err := sk.Decapsulate(ct); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("new read admitted after Destroy: %v", err)
	}
}

type heldMLKEMReader struct {
	release func()
	secret  <-chan [SharedKeySize]byte
}

func holdMLKEMReader(workers *sync.WaitGroup, sk *PrivateKey, ct []byte) heldMLKEMReader {
	ready, released := make(chan struct{}), make(chan struct{}, 1)
	secret := make(chan [SharedKeySize]byte, 1)
	workers.Go(func() {
		sk.mu.RLock()
		close(ready)
		<-released
		var ss [SharedKeySize]byte
		decapsulateLocal(paramTable[sk.params.id], sk.dk, ct, ss[:])
		sk.mu.RUnlock()
		secret <- ss
	})
	<-ready
	return heldMLKEMReader{
		release: func() {
			select {
			case released <- struct{}{}:
			default:
			}
		},
		secret: secret,
	}
}

func destroyMLKEMConcurrently(workers *sync.WaitGroup, sk *PrivateKey) <-chan struct{} {
	done := make(chan struct{})
	workers.Go(func() {
		sk.Destroy()
		close(done)
	})
	return done
}

func waitForMLKEMWriter(t *testing.T, sk *PrivateKey, first, second <-chan struct{}) {
	t.Helper()
	timer := time.NewTimer(2 * time.Second)
	defer timer.Stop()
	for {
		requireMLKEMDestroyPending(t, first, second)
		if writerWaitingForMLKEMReaders(sk) {
			return
		}
		select {
		case <-timer.C:
			t.Fatal("Destroy did not begin waiting for the readers")
		default:
			runtime.Gosched()
		}
	}
}

// The caller holds readers, so a failed TryRLock means a writer is waiting.
// The lock checker does not track the successful branch of TryRLock.
//
// +checklocksignore
func writerWaitingForMLKEMReaders(sk *PrivateKey) bool {
	if !sk.mu.TryRLock() {
		return true
	}
	sk.mu.RUnlock()
	return false
}

func requireMLKEMDestroyPending(t *testing.T, first, second <-chan struct{}) {
	t.Helper()
	select {
	case <-first:
		t.Fatal("first Destroy returned while a reader held the key")
	case <-second:
		t.Fatal("second Destroy returned while a reader held the key")
	default:
	}
}
