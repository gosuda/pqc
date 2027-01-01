package stateful

import (
	"bytes"
	"encoding/json"
	"errors"
	"os"
	"os/exec"
	"testing"
	"time"

	"gosuda.org/pqc"
	"gosuda.org/pqc/sign/stateful/internal/statecore"
)

const (
	recoveryProcessEnv = "PQC_STATEFUL_RECOVERY_PROCESS"
	recoveryExitCode   = 42
	recoveryStart      = 10
	recoveryMax        = 50
	recoveryBatch      = 4
	recoverySplit      = 10
	recoveryParentMax  = recoveryMax - recoverySplit
)

var (
	recoveryParent = [32]byte{1}
	recoveryChild  = [32]byte{2}
)

type recoveryRequest struct {
	Mode  string
	Dir   string
	Lease *[16]byte
}

type recoveryReceipt struct {
	Lease       [16]byte
	Reservation Reservation
	Split       [2]uint64
}

func TestFileStateStoreProcessRecovery(t *testing.T) {
	if os.Getenv(recoveryProcessEnv) == "1" {
		runRecoveryChild(t)
		return
	}
	t.Run("reservation_restart", testReservationRestart)
	t.Run("completed_split", testCompletedSplitRestart)
	t.Run("interrupted_split", testInterruptedSplitRestart)
	t.Run("torn_reservation", testTornReservationRestart)
	t.Run("both_slots_corrupt", testCorruptSlotsRestart)
}

type recoveryStore struct {
	t *testing.T
	s *FileStateStore
}

func openRecoveryStore(t *testing.T, dir string) recoveryStore {
	t.Helper()
	s, err := NewFileStateStore(dir)
	if err != nil {
		t.Fatal(err)
	}
	return recoveryStore{t: t, s: s}
}

func initRecoveryStore(t *testing.T) recoveryStore {
	t.Helper()
	r := openRecoveryStore(t, t.TempDir())
	err := r.s.Init(t.Context(), recoveryParent, recoveryStart, recoveryMax)
	if errors.Is(err, ErrUnsupportedStateStore) {
		t.Skip(err)
	}
	r.checkError("Init", err, nil)
	return r
}

func (r recoveryStore) checkError(op string, err, want error) {
	r.t.Helper()
	if !errors.Is(err, want) {
		r.t.Fatalf("%s: error = %v, want %v", op, err, want)
	}
}

func (r recoveryStore) acquire(key [32]byte) ([16]byte, uint64) {
	r.t.Helper()
	lease, epoch, err := r.s.AcquireLease(r.t.Context(), key, time.Minute)
	r.checkError("AcquireLease", err, nil)
	return lease, epoch
}

func (r recoveryStore) checkRange(key [32]byte, start, maxIndex uint64) {
	r.t.Helper()
	next, maxGot, err := r.s.Current(r.t.Context(), key)
	if err != nil || next != start || maxGot != maxIndex {
		r.t.Fatalf("Current(%x) = (%d, %d, %v), want (%d, %d, nil)", key, next, maxGot, err, start, maxIndex)
	}
}

func (r recoveryStore) drain(key [32]byte, start, maxIndex uint64) {
	r.t.Helper()
	r.checkRange(key, start, maxIndex)
	ctx := r.t.Context()
	lease, epoch := r.acquire(key)
	count := maxIndex - start
	got, err := r.s.Reserve(ctx, key, lease, count)
	want := Reservation{Start: start, Count: count, Epoch: epoch}
	if err != nil || got != want {
		r.t.Fatalf("Reserve(%x) = (%+v, %v), want (%+v, nil)", key, got, err, want)
	}
	_, err = r.s.Reserve(ctx, key, lease, 1)
	r.checkError("Reserve past range", err, pqc.ErrStateExhausted)
}

func (r recoveryStore) runChild(mode string, lease *[16]byte) recoveryReceipt {
	r.t.Helper()
	exe, err := os.Executable()
	r.checkError("Executable", err, nil)
	input, err := json.Marshal(recoveryRequest{Mode: mode, Dir: r.s.dir, Lease: lease})
	r.checkError("encode child request", err, nil)
	cmd := exec.CommandContext(r.t.Context(), exe, "-test.run=^TestFileStateStoreProcessRecovery$", "-test.timeout=15s")
	cmd.Env = append(os.Environ(), recoveryProcessEnv+"=1")
	cmd.Stdin = bytes.NewReader(input)
	out, err := cmd.CombinedOutput()
	var exitErr *exec.ExitError
	if !errors.As(err, &exitErr) || exitErr.ExitCode() != recoveryExitCode {
		r.t.Fatalf("child %s: expected exit %d, got %v\n%s", mode, recoveryExitCode, err, out)
	}
	var receipt recoveryReceipt
	if err := json.Unmarshal(out, &receipt); err != nil {
		r.t.Fatalf("child %s: decode receipt: %v\n%s", mode, err, out)
	}
	return receipt
}

func exitRecoveryChild(t *testing.T, receipt recoveryReceipt) {
	t.Helper()
	if err := json.NewEncoder(os.Stdout).Encode(receipt); err != nil {
		t.Fatal(err)
	}
	// Do not return through the test harness or unwind any Go defers.
	os.Exit(recoveryExitCode)
}

func runRecoveryChild(t *testing.T) {
	t.Helper()
	var req recoveryRequest
	if err := json.NewDecoder(os.Stdin).Decode(&req); err != nil {
		t.Fatal(err)
	}
	r := openRecoveryStore(t, req.Dir)
	ctx := t.Context()
	switch req.Mode {
	case "reserve":
		lease, _ := r.acquire(recoveryParent)
		if req.Lease != nil {
			_, err := r.s.Reserve(ctx, recoveryParent, *req.Lease, 1)
			r.checkError("Reserve with stale lease", err, ErrInvalidLease)
		}
		reservation, err := r.s.Reserve(ctx, recoveryParent, lease, recoveryBatch)
		r.checkError("Reserve", err, nil)
		exitRecoveryChild(t, recoveryReceipt{Lease: lease, Reservation: reservation})
	case "split":
		lease, _ := r.acquire(recoveryParent)
		lo, hi, err := r.s.SplitRange(ctx, recoveryParent, lease, recoveryChild, recoverySplit)
		r.checkError("SplitRange", err, nil)
		exitRecoveryChild(t, recoveryReceipt{Split: [2]uint64{lo, hi}})
	case "shrink":
		r.interruptSplit()
	case "tear":
		r.interruptReservation(*req.Lease)
	default:
		t.Fatalf("unknown recovery operation %q", req.Mode)
	}
}

func (r recoveryStore) interruptSplit() {
	r.t.Helper()
	lease, _ := r.acquire(recoveryParent)
	lo, hi := statecore.LeaseToPair(lease)
	r.checkError("withCreateLock", r.s.withCreateLock(func() error {
		child, err := r.s.shrinkParentSlot(recoveryParent, lo, hi, recoverySplit)
		if err != nil {
			return err
		}
		// The parent shrink is durable, but the child has not been published.
		exitRecoveryChild(r.t, recoveryReceipt{Split: [2]uint64{child.NextIndex, child.MaxIndex}})
		return nil
	}), nil)
}

func (r recoveryStore) interruptReservation(lease [16]byte) {
	r.t.Helper()
	lo, hi := statecore.LeaseToPair(lease)
	err := r.s.withLockedFile(recoveryParent, func(f *os.File) error {
		rec, active, err := r.s.readActiveSlot(f, recoveryParent)
		if err != nil {
			return err
		}
		next, _, _, ok := statecore.ReserveRangeState(rec.st, lo, hi, recoveryBatch)
		if !ok {
			return errors.New("could not prepare an unacknowledged reservation")
		}
		var raw [slotTotalSize]byte
		encodeSlot(&raw, slotRecord{seq: rec.seq + 1, keyID: recoveryParent, st: next}, r.s.crcTab)
		// Write the candidate body only. The inactive slot keeps its old
		// checksums, and the last synchronized slot is left intact. This
		// models a partial write, not loss of the acknowledged latest slot.
		if _, err := f.WriteAt(raw[:slotBodySize], int64(1-active)*slotTotalSize); err != nil {
			return err
		}
		exitRecoveryChild(r.t, recoveryReceipt{}) // confirms injection, not Reserve
		return nil
	})
	r.checkError("interrupt reservation", err, nil)
}

func testReservationRestart(t *testing.T) {
	r := initRecoveryStore(t)
	first := r.runChild("reserve", nil)
	if want := (Reservation{Start: recoveryStart, Count: recoveryBatch, Epoch: 1}); first.Reservation != want {
		t.Fatalf("first child reservation = %+v, want %+v", first.Reservation, want)
	}
	second := r.runChild("reserve", &first.Lease)
	checkRestartReservation(t, second.Reservation, first.Reservation, 2)

	reopened := openRecoveryStore(t, r.s.dir)
	got, err := reopened.s.Reserve(t.Context(), recoveryParent, second.Lease, recoveryBatch)
	reopened.checkError("Reserve after second restart", err, nil)
	checkRestartReservation(t, got, second.Reservation, 2)
}

func checkRestartReservation(t *testing.T, got, previous Reservation, epoch uint64) {
	t.Helper()
	if got.Start < previous.Start+previous.Count || got.Start > recoveryMax-recoveryBatch || got.Count != recoveryBatch || got.Epoch != epoch {
		t.Fatalf("reissued or invalid reservation %+v after %+v (want epoch %d)", got, previous, epoch)
	}
}

func testCompletedSplitRestart(t *testing.T) {
	r := initRecoveryStore(t)
	if got := r.runChild("split", nil).Split; got != [2]uint64{recoveryParentMax, recoveryMax} {
		t.Fatalf("child acknowledged split = %v, want [%d, %d)", got, recoveryParentMax, recoveryMax)
	}
	reopened := openRecoveryStore(t, r.s.dir)
	reopened.drain(recoveryParent, recoveryStart, recoveryParentMax)
	reopened.drain(recoveryChild, recoveryParentMax, recoveryMax)
}

func testInterruptedSplitRestart(t *testing.T) {
	r := initRecoveryStore(t)
	if got := r.runChild("shrink", nil).Split; got != [2]uint64{recoveryParentMax, recoveryMax} {
		t.Fatalf("interrupted split reached range %v, want [%d, %d)", got, recoveryParentMax, recoveryMax)
	}
	reopened := openRecoveryStore(t, r.s.dir)
	reopened.checkRange(recoveryParent, recoveryStart, recoveryParentMax)
	_, err := os.Stat(reopened.s.statePath(recoveryChild))
	reopened.checkError("child publication", err, os.ErrNotExist)

	// Retrying after the interruption must split from the smaller parent,
	// not reissue the abandoned tail. This also reacquires the creation lock.
	lease, _ := reopened.acquire(recoveryParent)
	lo, hi, err := reopened.s.SplitRange(t.Context(), recoveryParent, lease, recoveryChild, recoverySplit)
	reopened.checkError("retry SplitRange", err, nil)
	if lo != recoveryParentMax-recoverySplit || hi != recoveryParentMax {
		t.Fatalf("retry split = [%d, %d), want [%d, %d)", lo, hi, recoveryParentMax-recoverySplit, recoveryParentMax)
	}
	reopened.drain(recoveryParent, recoveryStart, lo)
	reopened.drain(recoveryChild, lo, hi)
}

func testTornReservationRestart(t *testing.T) {
	r := initRecoveryStore(t)
	acked := r.runChild("reserve", nil)
	r.runChild("tear", &acked.Lease)

	reopened := openRecoveryStore(t, r.s.dir)
	end := acked.Reservation.Start + acked.Reservation.Count
	reopened.checkRange(recoveryParent, end, recoveryMax)
	got, err := reopened.s.Reserve(t.Context(), recoveryParent, acked.Lease, recoveryBatch)
	reopened.checkError("Reserve after torn write", err, nil)
	checkRestartReservation(t, got, acked.Reservation, acked.Reservation.Epoch)
}

func testCorruptSlotsRestart(t *testing.T) {
	r := initRecoveryStore(t)
	acked := r.runChild("reserve", nil)
	err := r.s.withLockedFile(recoveryParent, func(f *os.File) error {
		for slot := range 2 {
			if _, err := f.WriteAt([]byte{0}, int64(slot)*slotTotalSize); err != nil {
				return err
			}
		}
		return nil
	})
	r.checkError("corrupt both slots", err, nil)

	reopened := openRecoveryStore(t, r.s.dir)
	ctx := t.Context()
	_, _, err = reopened.s.Current(ctx, recoveryParent)
	reopened.checkError("Current on corrupt state", err, pqc.ErrStateNotFound)
	_, _, err = reopened.s.AcquireLease(ctx, recoveryParent, time.Minute)
	reopened.checkError("AcquireLease on corrupt state", err, pqc.ErrStateNotFound)
	got, err := reopened.s.Reserve(ctx, recoveryParent, acked.Lease, 1)
	reopened.checkError("Reserve on corrupt state", err, pqc.ErrStateNotFound)
	if got != (Reservation{}) {
		t.Fatalf("corrupt state returned reservation %+v", got)
	}
	err = reopened.s.Init(ctx, recoveryParent, recoveryStart, recoveryMax)
	reopened.checkError("Init over corrupt state", err, pqc.ErrStateExists)
}
