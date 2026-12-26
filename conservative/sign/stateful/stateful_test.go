package stateful_test

import (
	"context"
	"encoding/hex"
	"errors"
	"os"
	"path/filepath"
	"sync"
	"testing"
	"time"

	"gosuda.org/pqc"
	"gosuda.org/pqc/conservative/sign/stateful"
	"gosuda.org/pqc/conservative/sign/stateful/statefultest"
)

func setupFileStoreLeases(t *testing.T, store *stateful.FileStateStore, keyID [32]byte) [16]byte {
	t.Helper()
	ctx := context.Background()
	if _, _, err := store.Current(ctx, keyID); !errors.Is(err, pqc.ErrStateNotFound) {
		t.Fatalf("uninitialized Current err = %v, want ErrStateNotFound", err)
	}
	if err := store.Init(ctx, keyID, 0, 100); err != nil {
		t.Fatalf("Init: %v", err)
	}
	if err := store.Init(ctx, keyID, 0, 100); !errors.Is(err, pqc.ErrStateExists) {
		t.Fatalf("duplicate Init err = %v, want ErrStateExists", err)
	}
	return exerciseLeaseFencing(t, store, keyID)
}

type leaseCheck struct {
	t     *testing.T
	store *stateful.FileStateStore
	keyID [32]byte
}

func (c leaseCheck) reserveEq(lease [16]byte, count uint64, want stateful.Reservation) {
	c.t.Helper()
	res, err := c.store.Reserve(context.Background(), c.keyID, lease, count)
	if err != nil || res != want {
		c.t.Fatalf("Reserve: %+v err=%v, want %+v", res, err, want)
	}
}

func exerciseLeaseFencing(t *testing.T, store *stateful.FileStateStore, keyID [32]byte) [16]byte {
	t.Helper()
	ctx := context.Background()
	lc := leaseCheck{t: t, store: store, keyID: keyID}
	lease1, ep1, err := store.AcquireLease(ctx, keyID, time.Minute)
	if err != nil || ep1 != 1 {
		t.Fatalf("AcquireLease 1: ep=%d err=%v", ep1, err)
	}
	lc.reserveEq(lease1, 5, stateful.Reservation{Start: 0, Count: 5, Epoch: 1})
	lease2, ep2, err := store.AcquireLease(ctx, keyID, time.Minute)
	if err != nil || ep2 != 2 {
		t.Fatalf("AcquireLease 2: ep=%d err=%v", ep2, err)
	}
	if _, err := store.Reserve(ctx, keyID, lease1, 1); !errors.Is(err, stateful.ErrInvalidLease) {
		t.Fatalf("fenced lease1 Reserve err = %v, want ErrInvalidLease", err)
	}
	lc.reserveEq(lease2, 3, stateful.Reservation{Start: 5, Count: 3, Epoch: 2})
	return lease2
}

func verifyTornSlotRecovery(t *testing.T, dir string, store *stateful.FileStateStore, keyID [32]byte) {
	t.Helper()
	stateFile := filepath.Join(dir, hex.EncodeToString(keyID[:])+".state")
	raw, err := os.ReadFile(stateFile)
	if err != nil {
		t.Fatal(err)
	}
	corrupted := append([]byte(nil), raw...)
	corrupted[10] ^= 0xFF
	if err := os.WriteFile(stateFile, corrupted, 0o600); err != nil {
		t.Fatal(err)
	}
	ni, mi, err := store.Current(context.Background(), keyID)
	if err != nil || mi != 100 || ni < 5 {
		t.Fatalf("torn-slot recovery failed: next=%d max=%d err=%v", ni, mi, err)
	}
	if err := os.WriteFile(stateFile, raw, 0o600); err != nil {
		t.Fatal(err)
	}
}

func assertCurrentRange(t *testing.T, store *stateful.FileStateStore, keyID [32]byte, want [2]uint64) {
	t.Helper()
	ni, mi, err := store.Current(context.Background(), keyID)
	if err != nil || ni != want[0] || mi != want[1] {
		t.Fatalf("Current = (%d,%d) err=%v, want (%d,%d)", ni, mi, err, want[0], want[1])
	}
}

func verifySplitRangeAndOverflow(t *testing.T, store *stateful.FileStateStore, keyID [32]byte, lease2 [16]byte) {
	t.Helper()
	ctx := context.Background()
	var childID [32]byte
	childID[0] = 0xB2
	cs, cm, err := store.SplitRange(ctx, keyID, lease2, childID, 30)
	if err != nil || cs != 70 || cm != 100 {
		t.Fatalf("SplitRange: cs=%d cm=%d err=%v", cs, cm, err)
	}
	assertCurrentRange(t, store, keyID, [2]uint64{8, 70})
	assertCurrentRange(t, store, childID, [2]uint64{70, 100})
	if _, err := store.Reserve(ctx, keyID, lease2, ^uint64(0)); !errors.Is(err, pqc.ErrStateExhausted) {
		t.Fatalf("overflow Reserve err = %v, want ErrStateExhausted", err)
	}
}

func TestFileStateStorePersistenceTornSlotAndSplit(t *testing.T) {
	dir := t.TempDir()
	store, err := stateful.NewFileStateStore(dir)
	if err != nil {
		t.Fatalf("NewFileStateStore: %v", err)
	}
	var keyID [32]byte
	keyID[0] = 0xA1
	if _, _, err := store.AcquireLease(context.Background(), keyID, -time.Second); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("negative ttl AcquireLease err = %v, want ErrInvalidInput", err)
	}
	lease2 := setupFileStoreLeases(t, store, keyID)
	verifyTornSlotRecovery(t, dir, store, keyID)
	verifySplitRangeAndOverflow(t, store, keyID, lease2)
}

func TestForkDetectionAndSplitRangeFaultInjection(t *testing.T) {
	if err := stateful.CheckFork(int64(os.Getpid())); err != nil {
		t.Fatalf("CheckFork(current PID) err = %v", err)
	}
	if err := stateful.CheckFork(int64(os.Getpid()) + 1); !errors.Is(err, stateful.ErrForkDetected) {
		t.Fatalf("CheckFork(wrong PID) err = %v, want ErrForkDetected", err)
	}

	ctx := context.Background()
	fs, err := stateful.NewFileStateStore(t.TempDir())
	if err != nil {
		t.Fatal(err)
	}
	faultFS := statefultest.NewFaultStateStore(fs)
	var parentID [32]byte
	parentID[0] = 0xE1
	if err := faultFS.Init(ctx, parentID, 0, 1000); err != nil {
		t.Fatal(err)
	}
	lease, _, err := faultFS.AcquireLease(ctx, parentID, time.Minute)
	if err != nil {
		t.Fatal(err)
	}

	runSplitRangeFaultLoop(t, faultFS, parentID, lease)
	ni, mi, err := fs.Current(ctx, parentID)
	if err != nil || ni > mi {
		t.Fatalf("FileStateStore Current after faults: next=%d max=%d err=%v", ni, mi, err)
	}
}

func runSplitRangeFaultLoop(t *testing.T, faultFS *statefultest.FaultStateStore, parentID [32]byte, lease [16]byte) {
	t.Helper()
	ctx := context.Background()
	used := make([]bool, 1000)
	markRange := func(start, count uint64) {
		for idx := start; idx < start+count; idx++ {
			if used[idx] {
				t.Fatalf("DUPLICATE OTS INDEX %d across Reserve/SplitRange fault injection", idx)
			}
			used[idx] = true
		}
	}
	for i := range 20 {
		faultFS.SetFaultMode(selectFaultMode(i))
		var childID [32]byte
		childID[0] = 0xF0
		childID[1] = byte(i)
		cs, cm, sErr := faultFS.SplitRange(ctx, parentID, lease, childID, 10)
		if sErr == nil {
			markRange(cs, cm-cs)
		}
		res, rErr := faultFS.Reserve(ctx, parentID, lease, 2)
		if rErr == nil {
			markRange(res.Start, res.Count)
		}
	}
}

func selectFaultMode(iter int) statefultest.FaultMode {
	switch iter % 4 {
	case 0:
		return statefultest.FaultPrePersist
	case 1:
		return statefultest.FaultPostPersist
	default:
		return statefultest.FaultNone
	}
}

type faultTracker struct {
	seen         []bool
	successCount int
	lastStart    uint64
	hasLast      bool
}

func (ft *faultTracker) record(t *testing.T, iter int, start uint64) {
	t.Helper()
	if start >= uint64(len(ft.seen)) {
		t.Fatalf("iter %d out-of-bounds index %d", iter, start)
	}
	if ft.seen[start] {
		t.Fatalf("DUPLICATE OTS INDEX %d at iter %d", start, iter)
	}
	if ft.hasLast && start <= ft.lastStart {
		t.Fatalf("NON-MONOTONIC OTS INDEX %d <= %d at iter %d", start, ft.lastStart, iter)
	}
	ft.seen[start] = true
	ft.lastStart = start
	ft.hasLast = true
	ft.successCount++
}

func TestFaultInjection100KCrashRecoveryZeroReuse(t *testing.T) {
	mem := statefultest.NewMemStateStore()
	faultStore := statefultest.NewFaultStateStore(mem)
	ctx := context.Background()

	var keyID [32]byte
	keyID[0] = 0xCC
	const totalCap = 200000
	if err := faultStore.Init(ctx, keyID, 0, totalCap); err != nil {
		t.Fatal(err)
	}
	lease, _, err := faultStore.AcquireLease(ctx, keyID, time.Minute)
	if err != nil {
		t.Fatal(err)
	}

	ft := faultTracker{seen: make([]bool, totalCap)}
	for i := range 100000 {
		faultStore.SetFaultMode(selectFaultMode(i))
		res, rErr := faultStore.Reserve(ctx, keyID, lease, 1)
		if rErr != nil {
			if !errors.Is(rErr, statefultest.ErrInjectedIO) {
				t.Fatalf("iter %d unexpected err: %v", i, rErr)
			}
			continue
		}
		ft.record(t, i, res.Start)
	}
	ni, _, err := faultStore.Current(ctx, keyID)
	if err != nil || ft.successCount != 50000 || ni != 75000 {
		t.Fatalf("unexpected counts: success=%d nextIndex=%d err=%v", ft.successCount, ni, err)
	}
}

func spawn4(wg *sync.WaitGroup, fn func()) {
	wg.Go(fn)
	wg.Go(fn)
	wg.Go(fn)
	wg.Go(fn)
}

func spawn16(wg *sync.WaitGroup, fn func()) {
	spawn4(wg, fn)
	spawn4(wg, fn)
	spawn4(wg, fn)
	spawn4(wg, fn)
}

func spawn64(wg *sync.WaitGroup, fn func()) {
	spawn16(wg, fn)
	spawn16(wg, fn)
	spawn16(wg, fn)
	spawn16(wg, fn)
}

func TestConcurrent64GoroutinesZeroDuplicateIndices(t *testing.T) {
	mem := statefultest.NewMemStateStore()
	ctx := context.Background()
	var keyID [32]byte
	keyID[0] = 0xDD
	const workers = 64
	const perWorker = 100
	const total = workers * perWorker

	if err := mem.Init(ctx, keyID, 0, total); err != nil {
		t.Fatal(err)
	}
	lease, _, err := mem.AcquireLease(ctx, keyID, time.Minute)
	if err != nil {
		t.Fatal(err)
	}

	var mu sync.Mutex
	seen := make([]bool, total)
	var wg sync.WaitGroup
	spawn64(&wg, func() {
		for range perWorker {
			res, err := mem.Reserve(ctx, keyID, lease, 1)
			if err != nil {
				t.Errorf("Reserve failed: %v", err)
				return
			}
			mu.Lock()
			if seen[res.Start] {
				t.Errorf("DUPLICATE OTS INDEX %d under concurrency", res.Start)
			}
			seen[res.Start] = true
			mu.Unlock()
		}
	})
	wg.Wait()
	for i, ok := range seen {
		if !ok {
			t.Fatalf("missing index %d out of %d", i, total)
		}
	}
	if _, err := mem.Reserve(ctx, keyID, lease, 1); !errors.Is(err, pqc.ErrStateExhausted) {
		t.Fatalf("expected ErrStateExhausted after %d reservations, got %v", total, err)
	}
}

func TestFileStateStoreZeroValueAndLeaseRenewal(t *testing.T) {
	ctx := context.Background()
	var keyID [32]byte
	keyID[0] = 0x91
	checkFileStateStoreZeroValue(t, ctx, keyID)
	checkFileStateStoreLeaseRenewal(t, ctx, keyID)
}

func checkFileStateStoreZeroValue(t *testing.T, ctx context.Context, keyID [32]byte) {
	t.Helper()
	var zeroFS stateful.FileStateStore
	if err := zeroFS.Init(ctx, keyID, 0, 10); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("zero FileStateStore.Init = %v, want ErrInvalidInput", err)
	}
	var nilFS *stateful.FileStateStore
	if _, _, err := nilFS.Current(ctx, keyID); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("nil FileStateStore.Current = %v, want ErrInvalidInput", err)
	}
}

func checkFileStateStoreLeaseRenewal(t *testing.T, ctx context.Context, keyID [32]byte) {
	t.Helper()
	fs, err := stateful.NewFileStateStore(t.TempDir())
	if err != nil {
		t.Fatal(err)
	}
	if err := fs.Init(ctx, keyID, 0, 10); err != nil {
		t.Fatal(err)
	}
	lease, ep1, err := fs.AcquireLease(ctx, keyID, time.Minute)
	if err != nil || ep1 != 1 {
		t.Fatalf("AcquireLease: ep=%d err=%v", ep1, err)
	}
	epRenew, err := fs.RenewLease(ctx, keyID, lease, time.Minute)
	if err != nil || epRenew != ep1 {
		t.Fatalf("RenewLease: ep=%d err=%v", epRenew, err)
	}
	if _, err := fs.RenewLease(ctx, keyID, [16]byte{}, time.Minute); !errors.Is(err, stateful.ErrInvalidLease) {
		t.Fatalf("RenewLease wrong lease = %v, want ErrInvalidLease", err)
	}
	if _, err := fs.RenewLease(ctx, keyID, lease, 0); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("RenewLease zero ttl = %v, want ErrInvalidInput", err)
	}
}
