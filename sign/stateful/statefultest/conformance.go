package statefultest

import (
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
	next, maxIndex, err := reopened.Current(t.Context(), key)
	if err != nil || next != 8 || maxIndex != 17 {
		t.Fatalf("Current after reopen = (%d, %d, %v), want (8, 17, nil)", next, maxIndex, err)
	}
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
