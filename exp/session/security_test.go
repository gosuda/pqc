package session

import (
	"encoding/binary"
	"errors"
	"sync"
	"testing"

	"gosuda.org/pqc"
)

// TestOpenRejectsControlFramesWithoutMutation verifies Session.Open rejects valid
// FrameRekeySym and FrameKEMRatchetReq frames without advancing keys, epochs, or replay window,
// so handing the exact same frame to Session.Receive immediately succeeds.
func TestOpenRejectsControlFramesWithoutMutation(t *testing.T) {
	iSess, rSess := runHandshakePair(t, SuiteMLKEM768AES256GCMCTX(), PatternPQIK, nil)
	aad := []byte("ctl-aad")
	checkOpenRejectsSymRekey(t, iSess, rSess, aad)
	checkOpenRejectsKEMRatchet(t, iSess, rSess, aad)
}

func checkOpenRejectsSymRekey(t *testing.T, iSess, rSess *Session, aad []byte) {
	t.Helper()
	rekeyFrame, err := iSess.SymmetricRekey(aad)
	if err != nil {
		t.Fatalf("SymmetricRekey: %v", err)
	}
	mustOpenFail(t, rSess, rekeyFrame, aad)
	if _, re := rSess.Epoch(); re != 0 {
		t.Fatalf("Open mutated recvEpoch to %d on FrameRekeySym", re)
	}
	if res, err := rSess.Receive(rekeyFrame, aad); err != nil || res.FrameType != FrameRekeySym {
		t.Fatalf("Receive after rejected Open failed: (%+v, %v)", res, err)
	}
}

func assertBlockedWhilePending(t *testing.T, s *Session, aad []byte) {
	t.Helper()
	if _, err := s.Seal([]byte("blocked"), aad); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("Seal while KEM ratchet pending err = %v, want ErrInvalidInput", err)
	}
	if _, err := s.SymmetricRekey(aad); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("SymmetricRekey while KEM ratchet pending err = %v, want ErrInvalidInput", err)
	}
}

func checkOpenRejectsKEMRatchet(t *testing.T, iSess, rSess *Session, aad []byte) {
	t.Helper()
	reqFrame, err := iSess.StartKEMRatchet(aad)
	if err != nil {
		t.Fatalf("StartKEMRatchet: %v", err)
	}
	assertBlockedWhilePending(t, iSess, aad)
	mustOpenFail(t, rSess, reqFrame, aad)
	if se, re := rSess.Epoch(); se != 0 || re != 1 {
		t.Fatalf("Open mutated epochs to (%d, %d) on FrameKEMRatchetReq", se, re)
	}
	resp, err := rSess.Receive(reqFrame, aad)
	if err != nil || resp.FrameType != FrameKEMRatchetReq || len(resp.Response) == 0 {
		t.Fatalf("Receive KEMRatchetReq after rejected Open: (%+v, %v)", resp, err)
	}
	if _, err := iSess.Receive(resp.Response, aad); err != nil {
		t.Fatalf("initiator finish ratchet: %v", err)
	}
}

// TestKEMRatchetDeadlockFreedomAndCancel verifies that a concurrent SymmetricRekey
// automatically supersedes a stale pending KEM ratchet (avoiding permanent PCS deadlock),
// and that CancelPendingKEMRatchet recovers from a lost datagram request.
func TestKEMRatchetDeadlockFreedomAndCancel(t *testing.T) {
	iSess, rSess := runHandshakePair(t, SuiteMLKEM768AES256GCMCTX(), PatternPQIK, nil)

	// Both start at (0,0): Initiator sends StartKEMRatchet(next=1) while Responder sends SymmetricRekey(0->1).
	req1, err := iSess.StartKEMRatchet(nil)
	if err != nil {
		t.Fatalf("StartKEMRatchet: %v", err)
	}
	sym1, err := rSess.SymmetricRekey(nil)
	if err != nil {
		t.Fatalf("SymmetricRekey: %v", err)
	}
	if _, err := rSess.Receive(req1, nil); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("stale req1 err = %v, want ErrOpenFailed", err)
	}
	if _, err := iSess.Receive(sym1, nil); err != nil {
		t.Fatalf("initiator Receive sym1: %v", err)
	}
	mustKEMRatchet(t, rSess, iSess, nil)
	if se, re := iSess.Epoch(); se != 2 || re != 2 {
		t.Fatalf("post-recovery epochs = (%d, %d), want (2, 2)", se, re)
	}
	checkCancelUnblocksSealAndRekey(t, iSess, rSess)
}

func checkCancelUnblocksSealAndRekey(t *testing.T, iSess, rSess *Session) {
	t.Helper()
	if _, err := iSess.StartKEMRatchet(nil); err != nil {
		t.Fatalf("StartKEMRatchet lost: %v", err)
	}
	assertBlockedWhilePending(t, iSess, nil)
	iSess.CancelPendingKEMRatchet()
	ct := mustSeal(t, iSess, []byte("unblocked"), nil)
	if got := mustOpen(t, rSess, ct, nil); string(got) != "unblocked" {
		t.Fatalf("Open after CancelPendingKEMRatchet = %q", got)
	}
	sym2, err := iSess.SymmetricRekey(nil)
	if err != nil {
		t.Fatalf("SymmetricRekey after CancelPendingKEMRatchet: %v", err)
	}
	if _, err := rSess.Receive(sym2, nil); err != nil {
		t.Fatalf("Receive sym2 after CancelPendingKEMRatchet: %v", err)
	}
}

// TestStaticKeyPinningAndPerFlightPayloadCap verifies RemoteStatic pinning in PQXX
// and exact 64 KiB payload caps on every handshake flight.
func TestStaticKeyPinningAndPerFlightPayloadCap(t *testing.T) {
	s := SuiteMLKEM768AES256GCMCTX()
	initSK := mustGenerateStatic(t, s)
	respSK := mustGenerateStatic(t, s)
	wrongSK := mustGenerateStatic(t, s)

	// Matching pin succeeds in PQXX.
	ihsOK := mustNewHandshake(t, HandshakeConfig{
		Suite: s, Pattern: PatternPQXX, Initiator: true,
		LocalStatic: initSK, RemoteStatic: respSK.PublicKey(),
	})
	rhsOK := mustNewHandshake(t, HandshakeConfig{
		Suite: s, Pattern: PatternPQXX, Initiator: false,
		LocalStatic: respSK, RemoteStatic: initSK.PublicKey(),
	})
	driveHandshakeFlights(t, PatternPQXX, ihsOK, rhsOK)

	// Mismatched pin aborts with ErrOpenFailed and clears RemoteStaticPublicKey.
	ihsBad := mustNewHandshake(t, HandshakeConfig{
		Suite: s, Pattern: PatternPQXX, Initiator: true,
		LocalStatic: initSK, RemoteStatic: wrongSK.PublicKey(),
	})
	rhsBad := mustNewHandshake(t, HandshakeConfig{
		Suite: s, Pattern: PatternPQXX, Initiator: false, LocalStatic: respSK,
	})
	m1, err := ihsBad.WriteMessage(nil)
	if err != nil {
		t.Fatalf("WriteMessage 1: %v", err)
	}
	if _, err := rhsBad.ReadMessage(m1); err != nil {
		t.Fatalf("ReadMessage 1: %v", err)
	}
	m2, err := rhsBad.WriteMessage(nil)
	if err != nil {
		t.Fatalf("WriteMessage 2: %v", err)
	}
	if _, err := ihsBad.ReadMessage(m2); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("mismatched pin err = %v, want ErrOpenFailed", err)
	}
	if ihsBad.RemoteStaticPublicKey() != nil {
		t.Fatal("aborted handshake kept non-nil RemoteStaticPublicKey")
	}

	checkPQXXFlight1OversizePayloadRejected(t, s, initSK, respSK)
}

func checkPQXXFlight1OversizePayloadRejected(t *testing.T, s Suite, initSK, respSK *StaticKeyPair) {
	t.Helper()
	ihs := mustNewHandshake(t, HandshakeConfig{Suite: s, Pattern: PatternPQXX, Initiator: true, LocalStatic: initSK})
	rhs := mustNewHandshake(t, HandshakeConfig{Suite: s, Pattern: PatternPQXX, Initiator: false, LocalStatic: respSK})
	m1, err := ihs.WriteMessage(make([]byte, maxHandshakePayload))
	if err != nil {
		t.Fatalf("WriteMessage 64KiB: %v", err)
	}
	// Craft 65537-byte payload frame by extending body by 1 byte and updating BodyLen.
	over := append(append([]byte(nil), m1...), 0x42)
	oldLen := binary.BigEndian.Uint32(over[11:15])
	binary.BigEndian.PutUint32(over[11:15], oldLen+1)
	if _, err := rhs.ReadMessage(over); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("oversized PQXX flight 1 err = %v, want ErrOpenFailed", err)
	}
}

// TestConcurrentKEMRatchetAndDestroyRace exercises concurrent StartKEMRatchet,
// CancelPendingKEMRatchet, Seal, Open, and Destroy under -race.
func TestConcurrentKEMRatchetAndDestroyRace(t *testing.T) {
	iSess, rSess := runHandshakePair(t, SuiteMLKEM768AES256GCMCTX(), PatternPQIK, nil)
	var wg sync.WaitGroup
	wg.Go(func() {
		for range 50 {
			_, _ = iSess.Seal([]byte("race"), nil)
			_, _ = iSess.Epoch()
		}
	})
	wg.Go(func() {
		for range 20 {
			if req, err := iSess.StartKEMRatchet(nil); err == nil {
				if resp, err := rSess.Receive(req, nil); err == nil && len(resp.Response) > 0 {
					_, _ = iSess.Receive(resp.Response, nil)
				}
			}
			iSess.CancelPendingKEMRatchet()
			if sym, err := iSess.SymmetricRekey(nil); err == nil {
				_, _ = rSess.Receive(sym, nil)
			}
		}
	})
	wg.Go(func() {
		for range 10 {
			_, _ = rSess.Seal([]byte("back"), nil)
		}
		iSess.Destroy()
		rSess.Destroy()
	})
	wg.Wait()
}
