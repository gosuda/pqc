package cookie_test

import (
	"bytes"
	"encoding/binary"
	"errors"
	"net/netip"
	"sync"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/cascade/cookie"
)

func sampleF1(tag byte) []byte {
	f1 := make([]byte, 128)
	for i := range f1 {
		f1[i] = byte(i) ^ tag
	}
	return f1
}

func mustGuard(t *testing.T) *cookie.CookieGuard {
	t.Helper()
	return mustGuardWithConfig(t, cookie.Config{})
}

func mustGuardWithConfig(t *testing.T, cfg cookie.Config) *cookie.CookieGuard {
	t.Helper()
	g, err := cookie.NewCookieGuardWithConfig(cfg)
	if err != nil {
		t.Fatalf("NewCookieGuard: %v", err)
	}
	t.Cleanup(g.Destroy)
	return g
}

func mustChallengeRetry(t *testing.T, g *cookie.CookieGuard, peer netip.AddrPort, f1 []byte) ([]byte, []byte) {
	t.Helper()
	ch, err := g.Challenge(peer, f1)
	if err != nil {
		t.Fatalf("Challenge: %v", err)
	}
	retry, err := cookie.WrapRetry(ch, f1)
	if err != nil {
		t.Fatalf("WrapRetry: %v", err)
	}
	return ch, retry
}

func assertUnwrapErr(t *testing.T, g *cookie.CookieGuard, peer netip.AddrPort, pkt []byte) {
	t.Helper()
	if _, _, err := g.Unwrap(peer, pkt, true); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("Unwrap err = %v, want ErrOpenFailed", err)
	}
}

func assertInitialUnwrap(t *testing.T, guard *cookie.CookieGuard, peer netip.AddrPort, f1 []byte) []byte {
	t.Helper()
	initPkt, err := cookie.WrapInitial(f1)
	if err != nil {
		t.Fatalf("WrapInitial: %v", err)
	}
	gotF1, needCh, err := guard.Unwrap(peer, initPkt, false)
	if err != nil || needCh || !bytes.Equal(gotF1, f1) {
		t.Fatalf("Unwrap(requireCookie=false) = (len=%d, needCh=%v, err=%v)", len(gotF1), needCh, err)
	}
	gotF1, needCh, err = guard.Unwrap(peer, initPkt, true)
	if err != nil || !needCh || !bytes.Equal(gotF1, f1) {
		t.Fatalf("Unwrap(requireCookie=true) = (len=%d, needCh=%v, err=%v)", len(gotF1), needCh, err)
	}
	return gotF1
}

func TestCookieGuardRoundTripAndUnmap(t *testing.T) {
	guard := mustGuard(t)
	peerV4 := netip.MustParseAddrPort("203.0.113.10:4433")
	peerV4Mapped := netip.MustParseAddrPort("[::ffff:203.0.113.10]:4433")
	f1 := sampleF1(0x5A)

	gotF1 := assertInitialUnwrap(t, guard, peerV4, f1)
	ch, retryPkt := mustChallengeRetry(t, guard, peerV4, gotF1)
	if len(ch) != cookie.ChallengeSize || ch[0] != 0x03 || binary.BigEndian.Uint64(ch[1:9]) != 1 {
		t.Fatalf("unexpected challenge header: len=%d tag=%#x bucket=%d", len(ch), ch[0], binary.BigEndian.Uint64(ch[1:9]))
	}

	verifiedF1, needCh, err := guard.Unwrap(peerV4Mapped, retryPkt, true)
	if err != nil || needCh || !bytes.Equal(verifiedF1, f1) {
		t.Fatalf("Unwrap(retry, v4-mapped) = (len=%d, needCh=%v, err=%v)", len(verifiedF1), needCh, err)
	}
	assertUnwrapErr(t, guard, peerV4, retryPkt)
}

func TestCookieGuardAntiAmplificationAndInvalidPeer(t *testing.T) {
	guard := mustGuard(t)
	validPeer := netip.MustParseAddrPort("198.51.100.7:9000")
	var invalidPeer netip.AddrPort

	if _, _, err := guard.Unwrap(invalidPeer, make([]byte, 80), true); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("Unwrap(invalidPeer) = %v, want ErrInvalidInput", err)
	}
	if _, err := guard.Challenge(invalidPeer, sampleF1(1)); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("Challenge(invalidPeer) = %v, want ErrInvalidInput", err)
	}

	shortInit := append([]byte{0x01}, make([]byte, 63)...)
	assertUnwrapErr(t, guard, validPeer, shortInit)
	shortRetry := append([]byte{0x02}, make([]byte, 8+16+63)...)
	assertUnwrapErr(t, guard, validPeer, shortRetry)

	// Forged bucket 0 must never match uninitialized prevKey.
	f1 := sampleF1(2)
	bucketZeroRetry := make([]byte, 1+8+16+len(f1))
	bucketZeroRetry[0] = 0x02
	copy(bucketZeroRetry[25:], f1)
	assertUnwrapErr(t, guard, validPeer, bucketZeroRetry)
}

func TestCookieGuardPeerBindingAndBadProbes(t *testing.T) {
	guard := mustGuard(t)
	validPeer := netip.MustParseAddrPort("198.51.100.7:9000")
	otherPeer := netip.MustParseAddrPort("198.51.100.8:9000")
	otherPort := netip.MustParseAddrPort("198.51.100.7:9001")
	f1 := sampleF1(2)

	ch, retryPkt := mustChallengeRetry(t, guard, validPeer, f1)
	assertUnwrapErr(t, guard, otherPeer, retryPkt)
	assertUnwrapErr(t, guard, otherPort, retryPkt)

	badMAC := append([]byte(nil), retryPkt...)
	badMAC[10] ^= 0xFF
	assertUnwrapErr(t, guard, validPeer, badMAC)

	// Legitimate retry still succeeds after failed probes (replay filter not poisoned).
	if _, _, err := guard.Unwrap(validPeer, retryPkt, true); err != nil {
		t.Fatalf("legitimate retry after bad probes failed: %v", err)
	}

	if _, err := cookie.WrapRetry(ch, sampleF1(99)); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("WrapRetry(wrong f1) = %v, want ErrInvalidInput", err)
	}
	badCh := append([]byte(nil), ch...)
	badCh[0] = 0x04
	if _, err := cookie.WrapRetry(badCh, f1); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("WrapRetry(bad tag) = %v, want ErrInvalidInput", err)
	}
}

func TestCookieGuardRotation(t *testing.T) {
	if _, err := cookie.NewCookieGuardWithConfig(cookie.Config{ReplayCapacity: -1}); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("ReplayCapacity -1 = %v, want ErrInvalidInput", err)
	}
	guard := mustGuardWithConfig(t, cookie.Config{ReplayCapacity: 2})
	peer := netip.MustParseAddrPort("[2001:db8::1]:12345")
	f1a := sampleF1(0x11)
	f1b := sampleF1(0x22)

	_, retryA := mustChallengeRetry(t, guard, peer, f1a)
	if err := guard.Rotate(); err != nil {
		t.Fatalf("Rotate 1: %v", err)
	}
	if _, _, err := guard.Unwrap(peer, retryA, true); err != nil {
		t.Fatalf("Unwrap(prevBucket retry) = %v", err)
	}
	assertUnwrapErr(t, guard, peer, retryA)

	_, retryB := mustChallengeRetry(t, guard, peer, f1b)
	if err := guard.Rotate(); err != nil {
		t.Fatalf("Rotate 2: %v", err)
	}
	assertUnwrapErr(t, guard, peer, retryA)
	if _, _, err := guard.Unwrap(peer, retryB, true); err != nil {
		t.Fatalf("bucket 2 retry in prev slot = %v", err)
	}
}

func TestCookieGuardReplayCapacityFIFO(t *testing.T) {
	guard := mustGuardWithConfig(t, cookie.Config{ReplayCapacity: 2})
	peer := netip.MustParseAddrPort("[2001:db8::1]:12345")
	f1a, f1b, f1c := sampleF1(0x11), sampleF1(0x22), sampleF1(0x33)

	_, r1 := mustChallengeRetry(t, guard, peer, f1a)
	_, r2 := mustChallengeRetry(t, guard, peer, f1b)
	_, r3 := mustChallengeRetry(t, guard, peer, f1c)

	for i, pkt := range [][]byte{r1, r2, r3} {
		if _, _, err := guard.Unwrap(peer, pkt, true); err != nil {
			t.Fatalf("r%d: %v", i+1, err)
		}
	}
	assertUnwrapErr(t, guard, peer, r2)
	assertUnwrapErr(t, guard, peer, r3)
	if _, _, err := guard.Unwrap(peer, r1, true); err != nil {
		t.Fatalf("evicted r1 should pass after FIFO eviction: %v", err)
	}
}

func runCookieWorker(t *testing.T, guard *cookie.CookieGuard, peer netip.AddrPort, idx byte) func() {
	return func() {
		for j := range 32 {
			msg := sampleF1(idx ^ byte(j))
			ch, err := guard.Challenge(peer, msg)
			if err != nil {
				return
			}
			retry, err := cookie.WrapRetry(ch, msg)
			if err != nil {
				t.Errorf("WrapRetry: %v", err)
				return
			}
			_, _, _ = guard.Unwrap(peer, retry, true)
		}
	}
}

func TestCookieGuardDestroyAndConcurrency(t *testing.T) {
	guard, err := cookie.NewCookieGuard()
	if err != nil {
		t.Fatalf("NewCookieGuard: %v", err)
	}
	peer := netip.MustParseAddrPort("192.0.2.5:8080")
	f1 := sampleF1(0x77)

	var wg sync.WaitGroup
	wg.Go(runCookieWorker(t, guard, peer, 0))
	wg.Go(runCookieWorker(t, guard, peer, 1))
	wg.Go(runCookieWorker(t, guard, peer, 2))
	wg.Go(runCookieWorker(t, guard, peer, 3))
	wg.Go(func() {
		for range 8 {
			_ = guard.Rotate()
		}
	})
	wg.Wait()

	guard.Destroy()
	guard.Destroy()

	if err := guard.Rotate(); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("Rotate after Destroy = %v, want ErrKeyDestroyed", err)
	}
	if _, err := guard.Challenge(peer, f1); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("Challenge after Destroy = %v, want ErrKeyDestroyed", err)
	}
	initPkt, _ := cookie.WrapInitial(f1)
	if _, _, err := guard.Unwrap(peer, initPkt, false); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("Unwrap after Destroy = %v, want ErrKeyDestroyed", err)
	}
}
