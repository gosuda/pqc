package xmss_test

import (
	"context"
	"encoding/binary"
	"errors"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/conservative/sign/stateful"
	"gosuda.org/pqc/conservative/sign/stateful/xmss"
)

var (
	errXMSSPreWrite  = errors.New("injected xmss pre-write store failure")
	errXMSSPostFsync = errors.New("injected xmss post-fsync crash failure")
	errXMSSCurrent   = errors.New("injected xmss store current failure")
)

type faultInjectXMSSStore struct {
	stateful.StateStore
	failBeforeNext bool
	failAfterNext  bool
	failCurrent    bool
	badReserveCnt  bool
	burnedStarts   []uint64
}

func (f *faultInjectXMSSStore) Reserve(ctx context.Context, keyID [32]byte, leaseID [16]byte, count uint64) (stateful.Reservation, error) {
	failBefore, failAfter, badCnt := f.failBeforeNext, f.failAfterNext, f.badReserveCnt
	f.failBeforeNext, f.failAfterNext, f.badReserveCnt = false, false, false

	if failBefore {
		return stateful.Reservation{}, errXMSSPreWrite
	}
	res, err := f.StateStore.Reserve(ctx, keyID, leaseID, count)
	if err != nil {
		return stateful.Reservation{}, err
	}
	if failAfter {
		f.burnedStarts = append(f.burnedStarts, res.Start)
		return stateful.Reservation{}, errXMSSPostFsync
	}
	if badCnt {
		res.Count = 2
	}
	return res, nil
}

func (f *faultInjectXMSSStore) Current(ctx context.Context, keyID [32]byte) (uint64, uint64, error) {
	if f.failCurrent {
		return 0, 0, errXMSSCurrent
	}
	return f.StateStore.Current(ctx, keyID)
}

func extractXMSSLeafIndex(t *testing.T, p xmss.Parameters, sig []byte) uint64 {
	t.Helper()
	if len(sig) < 4 {
		t.Fatalf("signature too short: %d", len(sig))
	}
	if p.String() == xmss.XMSSMTSHA2_20_4_256().String() {
		return uint64(sig[0])<<16 | uint64(sig[1])<<8 | uint64(sig[2])
	}
	return uint64(binary.BigEndian.Uint32(sig[0:4]))
}

type xmssCrashHarness struct {
	t       *testing.T
	ctx     context.Context
	dir     string
	params  xmss.Parameters
	wrapKey []byte
	blob    []byte
	seen    map[uint64]bool
}

func (h *xmssCrashHarness) signExpect(sk *xmss.PrivateKey, msg string, wantIdx uint64) {
	h.t.Helper()
	sig, err := sk.SignContext(h.ctx, []byte(msg))
	if err != nil {
		h.t.Fatalf("SignContext(%s): %v", msg, err)
	}
	if err := xmss.Verify(sk.PublicKey(), []byte(msg), sig); err != nil {
		h.t.Fatalf("Verify(%s): %v", msg, err)
	}
	idx := extractXMSSLeafIndex(h.t, sk.Parameters(), sig)
	if h.seen[idx] {
		h.t.Fatalf("reused XMSS OTS leaf index %d", idx)
	}
	if idx != wantIdx {
		h.t.Fatalf("leaf index(%s) = %d, want %d", msg, idx, wantIdx)
	}
	h.seen[idx] = true
}

func (h *xmssCrashHarness) expectSignError(sk *xmss.PrivateKey, msg string, wantErr error) {
	h.t.Helper()
	sig, err := sk.SignContext(h.ctx, []byte(msg))
	if !errors.Is(err, wantErr) || sig != nil {
		h.t.Fatalf("SignContext(%s) = (%v, %v), want (nil, %v)", msg, sig, err, wantErr)
	}
}

func (h *xmssCrashHarness) reopenAfterCrash() (*faultInjectXMSSStore, *xmss.PrivateKey) {
	h.t.Helper()
	fs, err := stateful.NewFileStateStore(h.dir)
	if err != nil {
		h.t.Fatal(err)
	}
	store := &faultInjectXMSSStore{StateStore: fs}
	sk, err := xmss.OpenPrivateKey(h.ctx, h.blob, store, h.wrapKey)
	if err != nil {
		h.t.Fatalf("OpenPrivateKey after crash: %v", err)
	}
	return store, sk
}

func TestXMSSCrashDurabilityMonotonicNoOTSReuse(t *testing.T) {
	wrapKey := make([]byte, stateful.WrapKeySize)
	wrapKey[0] = 0x84
	for _, p := range []xmss.Parameters{
		xmss.XMSSSHA2_10_256(),
		xmss.XMSSMTSHA2_20_4_256(),
	} {
		t.Run(p.String(), func(t *testing.T) {
			runXMSSCrashDurabilityScenario(t, p, wrapKey)
		})
	}
}

func runXMSSCrashDurabilityScenario(t *testing.T, p xmss.Parameters, wrapKey []byte) {
	t.Helper()
	h := &xmssCrashHarness{
		t: t, ctx: context.Background(), dir: t.TempDir(),
		params: p, wrapKey: wrapKey, seen: make(map[uint64]bool),
	}
	fs1, err := stateful.NewFileStateStore(h.dir)
	if err != nil {
		t.Fatal(err)
	}
	store1 := &faultInjectXMSSStore{StateStore: fs1}
	blob, sk1, err := xmss.GenerateKey(h.ctx, p, store1, wrapKey)
	if err != nil {
		t.Fatalf("GenerateKey: %v", err)
	}
	h.blob = blob

	h.signExpect(sk1, "xmss-msg-0", 0)

	// 1. Pre-write failure leaves index unadvanced.
	store1.failBeforeNext = true
	h.expectSignError(sk1, "xmss-pre-write", errXMSSPreWrite)
	h.signExpect(sk1, "xmss-msg-1", 1)

	// 2. Post-fsync crash burns leaf index 2; reload must fence sk1 and advance to 3.
	store1.failAfterNext = true
	h.expectSignError(sk1, "xmss-post-fsync", errXMSSPostFsync)
	if len(store1.burnedStarts) != 1 || store1.burnedStarts[0] != 2 {
		t.Fatalf("burnedStarts = %v, want [2]", store1.burnedStarts)
	}
	h.seen[2] = true

	store2, sk2 := h.reopenAfterCrash()
	defer sk2.Destroy()
	h.expectSignError(sk1, "xmss-zombie", stateful.ErrInvalidLease)
	sk1.Destroy()
	h.signExpect(sk2, "xmss-after-crash", 3)

	// 3. Double fault (post-fsync crash + corrupted count) burns indices 4 and 5; next reload uses 6.
	store2.failAfterNext = true
	h.expectSignError(sk2, "xmss-crash-2", errXMSSPostFsync)
	h.seen[4] = true
	store2.badReserveCnt = true
	h.expectSignError(sk2, "xmss-bad-count", pqc.ErrStateExhausted)
	h.seen[5] = true

	store3, sk3 := h.reopenAfterCrash()
	defer sk3.Destroy()
	h.signExpect(sk3, "xmss-msg-6", 6)

	// 4. Current() failure during OpenPrivateKey fails closed.
	store3.failCurrent = true
	if _, oErr := xmss.OpenPrivateKey(h.ctx, h.blob, store3, h.wrapKey); !errors.Is(oErr, errXMSSCurrent) {
		t.Fatalf("OpenPrivateKey with failing Current err = %v, want errXMSSCurrent", oErr)
	}
	store3.failCurrent = false

	rem, err := sk3.Remaining(h.ctx)
	if err != nil || rem != p.MaxSignatures()-7 {
		t.Fatalf("Remaining = %d (err=%v), want %d", rem, err, p.MaxSignatures()-7)
	}
}
