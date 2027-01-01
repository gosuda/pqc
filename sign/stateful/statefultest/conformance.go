package statefultest

import (
	"context"
	"errors"
	"sync"
	"testing"
	"time"

	"gosuda.org/pqc"
	"gosuda.org/pqc/sign/stateful"
)

// RunStoreConformance exercises StateStore through its public contract. newStore
// allocates a fresh namespace for each subtest and returns a function that opens
// the same namespace on each call. The open function should create independent
// handles for durable stores and register any cleanup with the subtest.
//
// This suite checks reopen behavior and wraps Reserve with FaultPostPersist to
// simulate a lost successful response. It is not a process-crash or rollback test.
// The renew subtest only exercises stores implementing stateful.LeaseRenewer.
func RunStoreConformance(t *testing.T, newStore func(*testing.T) func() stateful.StateStore) {
	t.Helper()
	t.Run("state_errors", func(t *testing.T) {
		checkStateErrors(t, newStore(t)())
	})
	t.Run("cancelled_context", func(t *testing.T) {
		checkCancelledContext(t, newStore(t)())
	})
	t.Run("reserve_then_reopen", func(t *testing.T) {
		checkReopen(t, newStore(t), false)
	})
	t.Run("reserve_post_persist_error", func(t *testing.T) {
		checkReopen(t, newStore(t), true)
	})
	t.Run("split_and_reserve_concurrently", func(t *testing.T) {
		checkSplit(t, newStore(t))
	})
	t.Run("renew", func(t *testing.T) {
		checkRenew(t, newStore(t)())
	})
}

type conformanceLease struct {
	key   [32]byte
	lease [16]byte
	epoch uint64
}

func checkStateErrors(t *testing.T, store stateful.StateStore) {
	t.Helper()
	ctx := t.Context()
	key := [32]byte{1}
	_, _, err := store.Current(ctx, key)
	checkStoreError(t, "Current missing key", err, pqc.ErrStateNotFound)
	_, _, err = store.AcquireLease(ctx, key, time.Hour)
	checkStoreError(t, "AcquireLease missing key", err, pqc.ErrStateNotFound)

	initConformanceRange(t, store, key)
	lease := acquireConformanceLease(t, store, key)
	lease.checkReservation(t, store, 5, 1)
	checkStoreError(t, "duplicate Init", store.Init(ctx, key, 0, 99), pqc.ErrStateExists)
	checkCurrentRange(t, store, key, [2]uint64{6, 17})

	for _, count := range []uint64{0, 12, ^uint64(0)} {
		if _, err := store.Reserve(ctx, key, lease.lease, count); !errors.Is(err, pqc.ErrStateExhausted) {
			t.Errorf("Reserve(%d) = %v, want ErrStateExhausted", count, err)
		}
		checkCurrentRange(t, store, key, [2]uint64{6, 17})
	}
	lease.checkReservation(t, store, 6, 1)
}

func checkCancelledContext(t *testing.T, store stateful.StateStore) {
	t.Helper()
	parent, child := [32]byte{1}, [32]byte{2}
	initConformanceRange(t, store, parent)
	lease := acquireConformanceLease(t, store, parent)
	ctx, cancel := context.WithCancel(t.Context())
	cancel()

	checkStoreError(t, "cancelled Init", store.Init(ctx, child, 0, 1), context.Canceled)
	_, _, err := store.Current(ctx, parent)
	checkStoreError(t, "cancelled Current", err, context.Canceled)
	_, _, err = store.AcquireLease(ctx, parent, time.Hour)
	checkStoreError(t, "cancelled AcquireLease", err, context.Canceled)
	_, err = store.Reserve(ctx, parent, lease.lease, 1)
	checkStoreError(t, "cancelled Reserve", err, context.Canceled)
	_, _, err = store.SplitRange(ctx, parent, lease.lease, child, 2)
	checkStoreError(t, "cancelled SplitRange", err, context.Canceled)

	checkCurrentRange(t, store, parent, [2]uint64{5, 17})
	_, _, err = store.Current(t.Context(), child)
	checkStoreError(t, "Current child after cancellation", err, pqc.ErrStateNotFound)
	lease.checkReservation(t, store, 5, 1)
}

func checkStoreError(t *testing.T, op string, err, want error) {
	t.Helper()
	if !errors.Is(err, want) {
		t.Errorf("%s = %v, want %v", op, err, want)
	}
}

func checkCurrentRange(t *testing.T, store stateful.StateStore, key [32]byte, want [2]uint64) {
	t.Helper()
	next, end, err := store.Current(t.Context(), key)
	if err != nil || [2]uint64{next, end} != want {
		t.Errorf("Current for key %x = (%d, %d, %v), want (%d, %d, nil)", key, next, end, err, want[0], want[1])
	}
}

func checkReopen(t *testing.T, open func() stateful.StateStore, postPersistError bool) {
	t.Helper()
	key := [32]byte{1}
	first := open()
	initConformanceRange(t, first, key)
	old := acquireConformanceLease(t, first, key)
	if postPersistError {
		old.reserveWithLostResponse(t, first)
	} else {
		old.checkReservation(t, first, 5, 3)
	}

	reopened := open()
	checkCurrentRange(t, reopened, key, [2]uint64{8, 17})
	fresh := acquireConformanceLease(t, reopened, key)
	if fresh.epoch <= old.epoch || fresh.lease == old.lease {
		t.Fatalf("reopen did not obtain a fresh fencing lease: epochs %d then %d", old.epoch, fresh.epoch)
	}
	if _, err := first.Reserve(t.Context(), key, old.lease, 1); !errors.Is(err, stateful.ErrInvalidLease) {
		t.Errorf("reservation with stale lease = %v, want ErrInvalidLease", err)
	}
	fresh.checkReservation(t, reopened, 8, 9)
	if _, err := reopened.Reserve(t.Context(), key, fresh.lease, 1); !errors.Is(err, pqc.ErrStateExhausted) {
		t.Errorf("reservation beyond max = %v, want ErrStateExhausted", err)
	}
}

func (l conformanceLease) reserveWithLostResponse(t *testing.T, store stateful.StateStore) {
	t.Helper()
	fault := NewFaultStateStore(store)
	fault.SetFaultMode(FaultPostPersist)
	got, err := fault.Reserve(t.Context(), l.key, l.lease, 3)
	if !errors.Is(err, ErrInjectedIO) || got != (stateful.Reservation{}) {
		t.Fatalf("post-persist Reserve = (%+v, %v), want no receipt and ErrInjectedIO", got, err)
	}
}

func checkSplit(t *testing.T, open func() stateful.StateStore) {
	t.Helper()
	parentKey, childKey := [32]byte{1}, [32]byte{2}
	parentStore := open()
	initConformanceRange(t, parentStore, parentKey)
	parent := acquireConformanceLease(t, parentStore, parentKey)
	parent.checkReservation(t, parentStore, 5, 2)
	start, maxIndex, err := parentStore.SplitRange(t.Context(), parentKey, parent.lease, childKey, 5)
	if err != nil || start != 12 || maxIndex != 17 {
		t.Fatalf("SplitRange = (%d, %d, %v), want (12, 17, nil)", start, maxIndex, err)
	}
	childStore := open()
	child := acquireConformanceLease(t, childStore, childKey)

	var workers sync.WaitGroup
	begin := make(chan struct{})
	workers.Go(func() {
		<-begin
		parent.drain(t, parentStore, 7, 12)
	})
	workers.Go(func() {
		<-begin
		child.drain(t, childStore, 12, 17)
	})
	close(begin)
	workers.Wait()
}

func checkRenew(t *testing.T, store stateful.StateStore) {
	t.Helper()
	renewer, ok := store.(stateful.LeaseRenewer)
	if !ok {
		t.Skip("store does not support lease renewal")
	}
	key := [32]byte{1}
	initConformanceRange(t, store, key)
	old := acquireConformanceLease(t, store, key)
	current := acquireConformanceLease(t, store, key)
	ctx, cancel := context.WithCancel(t.Context())
	cancel()
	_, err := renewer.RenewLease(ctx, key, current.lease, time.Hour)
	checkStoreError(t, "cancelled RenewLease", err, context.Canceled)
	if _, err := renewer.RenewLease(t.Context(), key, old.lease, time.Hour); !errors.Is(err, stateful.ErrInvalidLease) {
		t.Errorf("renewing stale lease = %v, want ErrInvalidLease", err)
	}
	epoch, err := renewer.RenewLease(t.Context(), key, current.lease, time.Hour)
	if err != nil || epoch != current.epoch {
		t.Fatalf("RenewLease = (%d, %v), want (%d, nil)", epoch, err, current.epoch)
	}
	current.checkReservation(t, store, 5, 1)
}

func initConformanceRange(t *testing.T, store stateful.StateStore, key [32]byte) {
	t.Helper()
	if err := store.Init(t.Context(), key, 5, 17); err != nil {
		t.Fatal(err)
	}
}

func acquireConformanceLease(t *testing.T, store stateful.StateStore, key [32]byte) conformanceLease {
	t.Helper()
	lease, epoch, err := store.AcquireLease(t.Context(), key, time.Hour)
	if err != nil {
		t.Fatal(err)
	}
	return conformanceLease{key: key, lease: lease, epoch: epoch}
}

func (l conformanceLease) checkReservation(t *testing.T, store stateful.StateStore, start, count uint64) bool {
	t.Helper()
	want := stateful.Reservation{Start: start, Count: count, Epoch: l.epoch}
	got, err := store.Reserve(t.Context(), l.key, l.lease, count)
	if err != nil || got != want {
		t.Errorf("Reserve for key %x = (%+v, %v), want (%+v, nil)", l.key, got, err, want)
		return false
	}
	return true
}

func (l conformanceLease) drain(t *testing.T, store stateful.StateStore, start, end uint64) {
	t.Helper()
	for index := start; index < end; index++ {
		if !l.checkReservation(t, store, index, 1) {
			return
		}
	}
	if _, err := store.Reserve(t.Context(), l.key, l.lease, 1); !errors.Is(err, pqc.ErrStateExhausted) {
		t.Errorf("Reserve past the end of key %x = %v, want ErrStateExhausted", l.key, err)
	}
}
