package lms

import (
	"context"
	"errors"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"gosuda.org/pqc"
	"gosuda.org/pqc/sign/stateful"
	"gosuda.org/pqc/sign/stateful/statefultest"
)

type blockingReserveStore struct {
	stateful.StateStore
	reserves atomic.Int64
	blockHit atomic.Bool
	entered  chan struct{}
	release  chan struct{}
}

func (s *blockingReserveStore) Reserve(ctx context.Context, keyID [32]byte, leaseID [16]byte, count uint64) (stateful.Reservation, error) {
	s.reserves.Add(1)
	if s.entered != nil && s.blockHit.CompareAndSwap(false, true) {
		close(s.entered)
		<-s.release
	}
	return s.StateStore.Reserve(ctx, keyID, leaseID, count)
}

func TestDestroyRejectsReserveBeforeTouchingStore(t *testing.T) {
	ctx := context.Background()
	wrapKey := make([]byte, stateful.WrapKeySize)
	wrapKey[0] = 0x31
	verifySequentialDestroySkipsReserve(t, ctx, wrapKey)
	verifyDestroyingFlagSkipsReserve(t, ctx, wrapKey)
	verifyNonBlockingDestroyDuringReserve(t, ctx, wrapKey)
}

func verifySequentialDestroySkipsReserve(t *testing.T, ctx context.Context, wrapKey []byte) {
	t.Helper()
	store := &blockingReserveStore{StateStore: statefultest.NewMemStateStore()}
	_, sk, err := GenerateKey(ctx, LMSSHA256M32H5W8(), store, wrapKey)
	if err != nil {
		t.Fatalf("GenerateKey: %v", err)
	}
	sk.Destroy()
	if _, err := sk.SignContext(ctx, []byte("after-destroy")); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("SignContext after Destroy = %v, want ErrKeyDestroyed", err)
	}
	if got := store.reserves.Load(); got != 0 {
		t.Fatalf("Reserve calls after Destroy = %d, want 0", got)
	}
}

func verifyDestroyingFlagSkipsReserve(t *testing.T, ctx context.Context, wrapKey []byte) {
	t.Helper()
	store := &blockingReserveStore{StateStore: statefultest.NewMemStateStore()}
	_, sk, err := GenerateKey(ctx, LMSSHA256M32H5W8(), store, wrapKey)
	if err != nil {
		t.Fatalf("GenerateKey: %v", err)
	}
	defer sk.Destroy()
	sk.destroying.Store(true)
	if _, err := sk.SignContext(ctx, []byte("during-destroy")); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("SignContext with destroying flag = %v, want ErrKeyDestroyed", err)
	}
	if got := store.reserves.Load(); got != 0 {
		t.Fatalf("Reserve calls with destroying flag = %d, want 0", got)
	}
}

func verifyNonBlockingDestroyDuringReserve(t *testing.T, ctx context.Context, wrapKey []byte) {
	t.Helper()
	store := &blockingReserveStore{
		StateStore: statefultest.NewMemStateStore(),
		entered:    make(chan struct{}),
		release:    make(chan struct{}),
	}
	_, sk, err := GenerateKey(ctx, LMSSHA256M32H5W8(), store, wrapKey)
	if err != nil {
		t.Fatalf("GenerateKey: %v", err)
	}
	var wg sync.WaitGroup
	inFlightErr := make(chan error, 1)
	wg.Go(func() {
		_, sErr := sk.SignContext(ctx, []byte("in-flight"))
		inFlightErr <- sErr
	})
	<-store.entered

	destroyDone := make(chan struct{})
	wg.Go(func() {
		sk.Destroy()
		close(destroyDone)
	})
	select {
	case <-destroyDone:
	case <-time.After(2 * time.Second):
		close(store.release)
		wg.Wait()
		t.Fatal("Destroy blocked while StateStore.Reserve was in flight")
	}

	if _, err := sk.SignContext(ctx, []byte("post-destroy")); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("SignContext after non-blocking Destroy = %v, want ErrKeyDestroyed", err)
	}
	if got := store.reserves.Load(); got != 1 {
		t.Fatalf("Reserve calls after non-blocking Destroy = %d, want 1", got)
	}
	close(store.release)
	wg.Wait()
	if err := <-inFlightErr; !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("in-flight SignContext after Destroy = %v, want ErrKeyDestroyed", err)
	}
}
