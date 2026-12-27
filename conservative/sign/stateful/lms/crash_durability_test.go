package lms_test

import (
	"context"
	"encoding/binary"
	"errors"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/conservative/sign/stateful"
	"gosuda.org/pqc/conservative/sign/stateful/lms"
)

var (
	errInjectedPreWrite  = errors.New("injected pre-write store failure")
	errInjectedPostFsync = errors.New("injected post-fsync crash failure")
	errInjectedCurrent   = errors.New("injected store current failure")
)

type faultInjectLMSStore struct {
	stateful.StateStore
	failBeforeNext bool
	failAfterNext  bool
	failCurrent    bool
	badReserveCnt  bool
	burnedStarts   []uint64
}

func (f *faultInjectLMSStore) Reserve(ctx context.Context, keyID [32]byte, leaseID [16]byte, count uint64) (stateful.Reservation, error) {
	failBefore, failAfter, badCnt := f.failBeforeNext, f.failAfterNext, f.badReserveCnt
	f.failBeforeNext, f.failAfterNext, f.badReserveCnt = false, false, false

	if failBefore {
		return stateful.Reservation{}, errInjectedPreWrite
	}
	res, err := f.StateStore.Reserve(ctx, keyID, leaseID, count)
	if err != nil {
		return stateful.Reservation{}, err
	}
	if failAfter {
		f.burnedStarts = append(f.burnedStarts, res.Start)
		return stateful.Reservation{}, errInjectedPostFsync
	}
	if badCnt {
		res.Count = 0
	}
	return res, nil
}

func (f *faultInjectLMSStore) Current(ctx context.Context, keyID [32]byte) (uint64, uint64, error) {
	if f.failCurrent {
		return 0, 0, errInjectedCurrent
	}
	return f.StateStore.Current(ctx, keyID)
}

func extractLMSLeafIndex(t *testing.T, p lms.Parameters, sig []byte) uint64 {
	t.Helper()
	if len(sig) < 8 {
		t.Fatalf("signature too short: %d", len(sig))
	}
	if p.String() == lms.HSS2LevelSHA256M32H5W8().String() {
		q0 := uint64(binary.BigEndian.Uint32(sig[4:8]))
		const sig1Off = 4 + 1292 + 56
		q1 := uint64(binary.BigEndian.Uint32(sig[sig1Off : sig1Off+4]))
		return (q0 << 5) | q1
	}
	return uint64(binary.BigEndian.Uint32(sig[0:4]))
}

type lmsCrashHarness struct {
	t       *testing.T
	ctx     context.Context
	dir     string
	params  lms.Parameters
	wrapKey []byte
	blob    []byte
	seen    map[uint64]bool
}

func (h *lmsCrashHarness) signExpect(sk *lms.PrivateKey, msg string, wantIdx uint64) {
	h.t.Helper()
	sig, err := sk.SignContext(h.ctx, []byte(msg))
	if err != nil {
		h.t.Fatalf("SignContext(%s): %v", msg, err)
	}
	if err := lms.Verify(sk.PublicKey(), []byte(msg), sig); err != nil {
		h.t.Fatalf("Verify(%s): %v", msg, err)
	}
	idx := extractLMSLeafIndex(h.t, sk.Parameters(), sig)
	if h.seen[idx] {
		h.t.Fatalf("reused LMS OTS leaf index %d", idx)
	}
	if idx != wantIdx {
		h.t.Fatalf("leaf index(%s) = %d, want %d", msg, idx, wantIdx)
	}
	h.seen[idx] = true
}

func (h *lmsCrashHarness) expectSignError(sk *lms.PrivateKey, msg string, wantErr error) {
	h.t.Helper()
	sig, err := sk.SignContext(h.ctx, []byte(msg))
	if !errors.Is(err, wantErr) || sig != nil {
		h.t.Fatalf("SignContext(%s) = (%v, %v), want (nil, %v)", msg, sig, err, wantErr)
	}
}

func (h *lmsCrashHarness) reopenAfterCrash() (*faultInjectLMSStore, *lms.PrivateKey) {
	h.t.Helper()
	fs, err := stateful.NewFileStateStore(h.dir)
	if err != nil {
		h.t.Fatal(err)
	}
	store := &faultInjectLMSStore{StateStore: fs}
	sk, err := lms.OpenPrivateKey(h.ctx, h.blob, store, h.wrapKey)
	if err != nil {
		h.t.Fatalf("OpenPrivateKey after crash: %v", err)
	}
	return store, sk
}

func TestLMSCrashDurabilityMonotonicNoOTSReuse(t *testing.T) {
	wrapKey := make([]byte, stateful.WrapKeySize)
	wrapKey[0] = 0x42
	for _, p := range []lms.Parameters{
		lms.LMSSHA256M32H5W8(),
		lms.HSS2LevelSHA256M32H5W8(),
	} {
		t.Run(p.String(), func(t *testing.T) {
			runLMSCrashDurabilityScenario(t, p, wrapKey)
		})
	}
}

func runLMSCrashDurabilityScenario(t *testing.T, p lms.Parameters, wrapKey []byte) {
	t.Helper()
	h := &lmsCrashHarness{
		t: t, ctx: context.Background(), dir: t.TempDir(),
		params: p, wrapKey: wrapKey, seen: make(map[uint64]bool),
	}
	fs1, err := stateful.NewFileStateStore(h.dir)
	if err != nil {
		t.Fatal(err)
	}
	store1 := &faultInjectLMSStore{StateStore: fs1}
	blob, sk1, err := lms.GenerateKey(h.ctx, p, store1, wrapKey)
	if err != nil {
		t.Fatalf("GenerateKey: %v", err)
	}
	h.blob = blob

	h.signExpect(sk1, "msg-0", 0)

	// 1. Pre-write failure leaves OTS leaf index unadvanced.
	store1.failBeforeNext = true
	h.expectSignError(sk1, "pre-write-fail", errInjectedPreWrite)
	h.signExpect(sk1, "msg-1", 1)

	// 2. Post-fsync crash burns leaf index 2; reload must fence sk1 and advance to 3.
	store1.failAfterNext = true
	h.expectSignError(sk1, "post-fsync-crash", errInjectedPostFsync)
	if len(store1.burnedStarts) != 1 || store1.burnedStarts[0] != 2 {
		t.Fatalf("burnedStarts = %v, want [2]", store1.burnedStarts)
	}
	h.seen[2] = true

	store2, sk2 := h.reopenAfterCrash()
	defer sk2.Destroy()
	h.expectSignError(sk1, "zombie-old-handle", stateful.ErrInvalidLease)
	sk1.Destroy()
	h.signExpect(sk2, "msg-after-crash", 3)

	// 3. Corrupted reserve count fails closed; persisted index 4 is skipped.
	store2.badReserveCnt = true
	h.expectSignError(sk2, "bad-count", pqc.ErrStateExhausted)
	h.seen[4] = true
	h.signExpect(sk2, "msg-5", 5)

	// 4. Current() failure during OpenPrivateKey fails closed.
	store2.failCurrent = true
	if _, oErr := lms.OpenPrivateKey(h.ctx, h.blob, store2, h.wrapKey); !errors.Is(oErr, errInjectedCurrent) {
		t.Fatalf("OpenPrivateKey with failing Current err = %v, want errInjectedCurrent", oErr)
	}
	store2.failCurrent = false

	rem, err := sk2.Remaining(h.ctx)
	if err != nil || rem != p.MaxSignatures()-6 {
		t.Fatalf("Remaining = %d (err=%v), want %d", rem, err, p.MaxSignatures()-6)
	}
}
