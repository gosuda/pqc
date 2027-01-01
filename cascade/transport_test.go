package cascade_test

import (
	"bytes"
	"errors"
	"io"
	"os"
	"strconv"
	"sync"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/cascade"
)

func mustSeal(t *testing.T, sess *cascade.Session, pt, aad []byte) []byte {
	t.Helper()
	pkt, err := sess.Seal(pt, aad)
	if err != nil {
		t.Fatalf("Seal(%q): %v", pt, err)
	}
	return pkt
}

func mustOpenEvent(t *testing.T, sess *cascade.Session, pkt, aad []byte) (cascade.Event, []byte) {
	t.Helper()
	ev, pt, err := sess.Open(pkt, aad)
	if err != nil {
		t.Fatalf("Open: %v", err)
	}
	return ev, pt
}

func verifyInitialConfirmationState(t *testing.T, sp sessionPair) {
	t.Helper()
	if !sp.iSess.PeerConfirmed() {
		t.Fatal("initiator PeerConfirmed must start true")
	}
	if sp.rSess.PeerConfirmed() {
		t.Fatal("responder PeerConfirmed must start false")
	}
	if _, _, err := sp.rSess.NextPSK(); !errors.Is(err, cascade.ErrNotConfirmed) {
		t.Fatalf("R.NextPSK before confirmation = %v, want ErrNotConfirmed", err)
	}
}

func verifyNextPSKMatch(t *testing.T, sp sessionPair, wantHeaderMask bool) {
	t.Helper()
	pskI, idI, err := sp.iSess.NextPSK()
	if err != nil {
		t.Fatalf("I.NextPSK: %v", err)
	}
	pskR, idR, err := sp.rSess.NextPSK()
	if err != nil || pskI != pskR || idI != idR {
		t.Fatalf("NextPSK mismatch: err=%v eqPSK=%v eqID=%v", err, pskI == pskR, idI == idR)
	}
	if sp.iSess.Security().Has(pqc.AttrINDDollar) != wantHeaderMask {
		t.Fatalf("AttrINDDollar = %v, want %v", sp.iSess.Security().Has(pqc.AttrINDDollar), wantHeaderMask)
	}
}

func verifyOutOfOrderOpenAndReplay(t *testing.T, rSess *cascade.Session, p0, p1 []byte) {
	t.Helper()
	aad := []byte("dg-aad")
	ev1, pt1 := mustOpenEvent(t, rSess, p1, aad)
	if ev1.Kind != cascade.EventAppControl || string(pt1) != "ctrl-1" || !ev1.PeerJustConfirmed {
		t.Fatalf("Open p1 = (%+v, %q)", ev1, pt1)
	}
	if !rSess.PeerConfirmed() {
		t.Fatal("responder PeerConfirmed did not flip true")
	}

	ev0, pt0 := mustOpenEvent(t, rSess, p0, aad)
	if ev0.Kind != cascade.EventData || string(pt0) != "hello-0" || ev0.PeerJustConfirmed {
		t.Fatalf("Open p0 = (%+v, %q)", ev0, pt0)
	}
	if _, _, err := rSess.Open(p0, aad); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("replay p0 = %v, want ErrOpenFailed", err)
	}
}

func verifyDatagramAndConfirmation(t *testing.T, sp sessionPair, wantHeaderMask bool) {
	t.Helper()
	verifyInitialConfirmationState(t, sp)

	aad := []byte("dg-aad")
	p0 := mustSeal(t, sp.iSess, []byte("hello-0"), aad)
	p1, err := sp.iSess.SealControl([]byte("ctrl-1"), aad)
	if err != nil {
		t.Fatalf("SealControl 1: %v", err)
	}
	verifyOutOfOrderOpenAndReplay(t, sp.rSess, p0, p1)
	verifyNextPSKMatch(t, sp, wantHeaderMask)
}

func TestNextPSKDuringDestroy(t *testing.T) {
	s := cascade.Default()
	alice, bob := mustIdentity(t, s), mustIdentity(t, s)
	sp := runIKHandshake(t,
		cascade.ClientConfig{Identity: alice, Peer: cascade.PinnedPeer(bob.PublicKey())},
		cascade.ServerConfig{Identity: bob, Peer: cascade.PinnedPeer(alice.PublicKey())},
	)
	verifyInitialConfirmationState(t, sp)
	pkt := mustSeal(t, sp.iSess, []byte("confirm"), nil)
	mustOpenEvent(t, sp.rSess, pkt, nil)
	want, id, err := sp.iSess.NextPSK()
	if err != nil {
		t.Fatal(err)
	}
	defer clear(want[:])
	check := func() {
		key, gotID, err := sp.rSess.NextPSK()
		defer clear(key[:])
		switch {
		case err == nil:
			if key != want || gotID != id {
				t.Error("resumption copy overlaps key destruction")
			}
		case errors.Is(err, pqc.ErrKeyDestroyed):
			if key != [32]byte{} || gotID != [8]byte{} {
				t.Error("destroyed session returned resumption material")
			}
		default:
			t.Errorf("unexpected NextPSK error: %v", err)
		}
	}
	check()
	start := make(chan struct{})
	var group sync.WaitGroup
	reader := func() {
		<-start
		for range 8 {
			check()
		}
	}
	group.Go(reader)
	group.Go(reader)
	group.Go(func() { <-start; sp.rSess.Destroy() })
	close(start)
	group.Wait()
	check()
	if _, _, err := sp.rSess.NextPSK(); !errors.Is(err, pqc.ErrKeyDestroyed) || sp.rSess.PeerConfirmed() {
		t.Fatal("session remained confirmed after destruction")
	}
}

func verifyPostRatchetExchange(t *testing.T, initSess, respSess *cascade.Session, aad []byte) {
	t.Helper()
	newI := mustSeal(t, initSess, []byte("post-ratchet-i"), aad)
	evNewI, ptNewI := mustOpenEvent(t, respSess, newI, aad)
	if evNewI.Kind != cascade.EventData || string(ptNewI) != "post-ratchet-i" {
		t.Fatalf("Open post-ratchet I = (%+v, %q)", evNewI, ptNewI)
	}

	newR := mustSeal(t, respSess, []byte("post-ratchet-r"), aad)
	evNewR, ptNewR := mustOpenEvent(t, initSess, newR, aad)
	if evNewR.Kind != cascade.EventData || string(ptNewR) != "post-ratchet-r" {
		t.Fatalf("Open post-ratchet R = (%+v, %q)", evNewR, ptNewR)
	}
}

func runSingleKEMRatchet(t *testing.T, initSess, respSess *cascade.Session, aad []byte) {
	t.Helper()
	inFlightOld := mustSeal(t, respSess, []byte("in-flight-old"), aad)

	rInitPkt, err := initSess.AppendKEMRatchetInit(nil, aad)
	if err != nil {
		t.Fatalf("AppendKEMRatchetInit: %v", err)
	}
	if _, err := initSess.AppendKEMRatchetInit(nil, aad); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("duplicate AppendKEMRatchetInit = %v, want ErrInvalidInput", err)
	}

	evInit, _ := mustOpenEvent(t, respSess, rInitPkt, aad)
	if evInit.Kind != cascade.EventKEMRatchetInit || len(evInit.RatchetInit) == 0 {
		t.Fatalf("Open ratchet init = %+v", evInit)
	}
	rRespPkt, err := respSess.AppendKEMRatchetResp(nil, evInit.RatchetInit, aad)
	if err != nil {
		t.Fatalf("AppendKEMRatchetResp: %v", err)
	}
	evDone, _ := mustOpenEvent(t, initSess, rRespPkt, aad)
	if evDone.Kind != cascade.EventKEMRatchetComplete {
		t.Fatalf("Open ratchet resp = %+v", evDone)
	}

	evOld, ptOld := mustOpenEvent(t, initSess, inFlightOld, aad)
	if evOld.Kind != cascade.EventData || string(ptOld) != "in-flight-old" {
		t.Fatalf("Open in-flight old epoch = (%+v, %q)", evOld, ptOld)
	}
	verifyPostRatchetExchange(t, initSess, respSess, aad)
}

func TestCascadeBilateralKEMRatchetAndSimultaneousTieBreak(t *testing.T) {
	for _, mask := range []bool{false, true} {
		s := cascade.Default()
		alice := mustIdentity(t, s)
		bob := mustIdentity(t, s)
		sp := runIKHandshake(t,
			cascade.ClientConfig{Identity: alice, Peer: cascade.PinnedPeer(bob.PublicKey()), Datagram: cascade.DatagramConfig{HeaderMask: mask}},
			cascade.ServerConfig{Identity: bob, Peer: cascade.AnyPeer(), Datagram: cascade.DatagramConfig{HeaderMask: mask}},
		)
		aad := []byte("ratchet-aad")
		runSingleKEMRatchet(t, sp.iSess, sp.rSess, aad)
		runSingleKEMRatchet(t, sp.rSess, sp.iSess, aad)

		initI, err := sp.iSess.AppendKEMRatchetInit(nil, aad)
		if err != nil {
			t.Fatalf("simultaneous init I: %v", err)
		}
		initR, err := sp.rSess.AppendKEMRatchetInit(nil, aad)
		if err != nil {
			t.Fatalf("simultaneous init R: %v", err)
		}
		evOnI, _ := mustOpenEvent(t, sp.iSess, initR, aad)
		evOnR, _ := mustOpenEvent(t, sp.rSess, initI, aad)
		completeSimultaneousRatchet(t, sp, [2]cascade.Event{evOnI, evOnR}, aad)
	}
}

func selectTieBreakWinner(t *testing.T, sp sessionPair, evs [2]cascade.Event) (*cascade.Session, *cascade.Session, []byte) {
	t.Helper()
	switch {
	case evs[0].Kind == cascade.EventPadding && evs[1].Kind == cascade.EventKEMRatchetInit:
		return sp.iSess, sp.rSess, evs[1].RatchetInit
	case evs[1].Kind == cascade.EventPadding && evs[0].Kind == cascade.EventKEMRatchetInit:
		return sp.rSess, sp.iSess, evs[0].RatchetInit
	default:
		t.Fatalf("simultaneous tie-break failed: onI=%v onR=%v", evs[0].Kind, evs[1].Kind)
		return nil, nil, nil
	}
}

func completeSimultaneousRatchet(t *testing.T, sp sessionPair, evs [2]cascade.Event, aad []byte) {
	t.Helper()
	winner, loser, loserInit := selectTieBreakWinner(t, sp, evs)
	respPkt, err := loser.AppendKEMRatchetResp(nil, loserInit, aad)
	if err != nil {
		t.Fatalf("loser AppendKEMRatchetResp: %v", err)
	}
	evDone, _ := mustOpenEvent(t, winner, respPkt, aad)
	if evDone.Kind != cascade.EventKEMRatchetComplete {
		t.Fatalf("winner Open resp = %+v", evDone)
	}
	verifyPostRatchetExchange(t, winner, loser, aad)
}

func orderTieBreakSessions(t *testing.T, alice, bob *cascade.Identity, sp sessionPair) (winner, loser *cascade.Session) {
	t.Helper()
	aBin, err := alice.PublicKey().MarshalBinary()
	if err != nil {
		t.Fatalf("alice MarshalBinary: %v", err)
	}
	bBin, err := bob.PublicKey().MarshalBinary()
	if err != nil {
		t.Fatalf("bob MarshalBinary: %v", err)
	}
	if bytes.Compare(aBin, bBin) <= 0 {
		return sp.iSess, sp.rSess
	}
	return sp.rSess, sp.iSess
}

type ratchetPeers struct {
	winner *cascade.Session
	loser  *cascade.Session
	aad    []byte
}

func promoteSimultaneousEpoch1(t *testing.T, peers ratchetPeers, initWinner []byte) {
	t.Helper()
	evOnLoser, _ := mustOpenEvent(t, peers.loser, initWinner, peers.aad)
	if evOnLoser.Kind != cascade.EventKEMRatchetInit || len(evOnLoser.RatchetInit) == 0 {
		t.Fatalf("loser Open winner init = %+v", evOnLoser)
	}
	respLoser, err := peers.loser.AppendKEMRatchetResp(nil, evOnLoser.RatchetInit, peers.aad)
	if err != nil {
		t.Fatalf("loser AppendKEMRatchetResp: %v", err)
	}
	evDone, _ := mustOpenEvent(t, peers.winner, respLoser, peers.aad)
	if evDone.Kind != cascade.EventKEMRatchetComplete {
		t.Fatalf("winner Open resp = %+v", evDone)
	}
	exchangeEpoch1Packets(t, peers)
}

func exchangeEpoch1Packets(t *testing.T, peers ratchetPeers) {
	t.Helper()
	// Winner sends epoch-1 packet promoting loser (switching loser sendEpoch -> 1),
	// then loser sends epoch-1 packet promoting winner (placing epoch 0 into winner prevSlot).
	wEp1 := mustSeal(t, peers.winner, []byte("winner-ep1"), peers.aad)
	evW, ptW := mustOpenEvent(t, peers.loser, wEp1, peers.aad)
	if evW.Kind != cascade.EventData || evW.Epoch != 1 || string(ptW) != "winner-ep1" {
		t.Fatalf("loser Open winner ep1 = (%+v, %q)", evW, ptW)
	}
	lEp1 := mustSeal(t, peers.loser, []byte("loser-ep1"), peers.aad)
	evL, ptL := mustOpenEvent(t, peers.winner, lEp1, peers.aad)
	if evL.Kind != cascade.EventData || evL.Epoch != 1 || string(ptL) != "loser-ep1" {
		t.Fatalf("winner Open loser ep1 = (%+v, %q)", evL, ptL)
	}
}

func TestSimultaneousRatchetDelayedLoserInitDoesNotDeadlock(t *testing.T) {
	for _, mask := range []bool{false, true} {
		s := cascade.Default()
		alice := mustIdentity(t, s)
		bob := mustIdentity(t, s)
		sp := runIKHandshake(t,
			cascade.ClientConfig{Identity: alice, Peer: cascade.PinnedPeer(bob.PublicKey()), Datagram: cascade.DatagramConfig{HeaderMask: mask}},
			cascade.ServerConfig{Identity: bob, Peer: cascade.AnyPeer(), Datagram: cascade.DatagramConfig{HeaderMask: mask}},
		)
		aad := []byte("delayed-loser-aad")
		winner, loser := orderTieBreakSessions(t, alice, bob, sp)

		initWinner, err := winner.AppendKEMRatchetInit(nil, aad)
		if err != nil {
			t.Fatalf("winner AppendKEMRatchetInit: %v", err)
		}
		initLoser, err := loser.AppendKEMRatchetInit(nil, aad)
		if err != nil {
			t.Fatalf("loser AppendKEMRatchetInit: %v", err)
		}
		promoteSimultaneousEpoch1(t, ratchetPeers{winner: winner, loser: loser, aad: aad}, initWinner)

		// Deliver loser's delayed epoch-0 FrameKEMRatchetInit after winner promoted to epoch 1.
		evDelayed, ptDelayed := mustOpenEvent(t, winner, initLoser, aad)
		if evDelayed.Kind != cascade.EventPadding || evDelayed.Epoch != 0 || len(ptDelayed) != 0 || len(evDelayed.RatchetInit) != 0 {
			t.Fatalf("delayed prevSlot ratchet init = (%+v, len=%d), want EventPadding epoch 0 empty", evDelayed, len(ptDelayed))
		}
		if _, _, err := winner.Open(initLoser, aad); !errors.Is(err, pqc.ErrOpenFailed) {
			t.Fatalf("replayed delayed prevSlot ratchet init = %v, want ErrOpenFailed", err)
		}

		// Subsequent bilateral ratchets (epoch 1 -> 2 and 2 -> 3) must complete cleanly in both directions.
		runSingleKEMRatchet(t, winner, loser, aad)
		runSingleKEMRatchet(t, loser, winner, aad)
	}
}

func applyReaderAbortAction(t *testing.T, sr *cascade.StreamReader, rSess *cascade.Session, action string) {
	t.Helper()
	switch action {
	case "close":
		if err := sr.Close(); !errors.Is(err, pqc.ErrStreamIncomplete) {
			t.Fatalf("sr.Close 1 = %v, want ErrStreamIncomplete", err)
		}
		if err := sr.Close(); !errors.Is(err, pqc.ErrStreamIncomplete) {
			t.Fatalf("sr.Close 2 = %v, want ErrStreamIncomplete", err)
		}
	case "abort":
		if err := sr.Abort(); err != nil {
			t.Fatalf("sr.Abort: %v", err)
		}
	case "session-destroy":
		rSess.Destroy()
	}
}

func TestStreamReaderCloseAbortNoSilentEOF(t *testing.T) {
	s := cascade.Default()
	alice := mustIdentity(t, s)
	bob := mustIdentity(t, s)

	for _, action := range []string{"close", "abort", "session-destroy"} {
		t.Run(action, func(t *testing.T) {
			sp := runIKHandshake(t,
				cascade.ClientConfig{Identity: alice, Peer: cascade.PinnedPeer(bob.PublicKey())},
				cascade.ServerConfig{Identity: bob, Peer: cascade.AnyPeer()},
			)
			var wireBuf bytes.Buffer
			sw, err := sp.iSess.NewWriter(&wireBuf, nil)
			if err != nil {
				t.Fatalf("NewWriter: %v", err)
			}
			defer sw.Abort()
			if _, err := sw.Write([]byte("partial-data")); err != nil {
				t.Fatalf("Write: %v", err)
			}
			sr, err := sp.rSess.NewReader(&wireBuf, nil)
			if err != nil {
				t.Fatalf("NewReader: %v", err)
			}
			defer sr.Abort()

			verifyReaderAfterAbortAction(t, sr, sp.rSess, action)
		})
	}
}

func verifyReaderAfterAbortAction(t *testing.T, sr *cascade.StreamReader, sess *cascade.Session, action string) {
	t.Helper()
	applyReaderAbortAction(t, sr, sess, action)
	want := pqc.ErrClosed
	if action == "session-destroy" {
		want = pqc.ErrKeyDestroyed
	}
	n, err := sr.Read(make([]byte, 32))
	if n != 0 || !errors.Is(err, want) {
		t.Fatalf("Read after %s = (%d, %v), want (0, %v)", action, n, err, want)
	}
}

func verifyStreamWriterIdempotentClose(t *testing.T, sw *cascade.StreamWriter) {
	t.Helper()
	if err := sw.Close(); err != nil {
		t.Fatalf("Close 1: %v", err)
	}
	if err := sw.Close(); err != nil {
		t.Fatalf("Close 2 (idempotent): %v", err)
	}
	if _, err := sw.Write([]byte("after-close")); !errors.Is(err, pqc.ErrClosed) {
		t.Fatalf("Write after Close = %v, want ErrClosed", err)
	}
	if err := sw.Rekey(); !errors.Is(err, pqc.ErrClosed) {
		t.Fatalf("Rekey after Close = %v, want ErrClosed", err)
	}
}

func verifyStreamReaderEOFAndLocalClose(t *testing.T, sr *cascade.StreamReader, want string) {
	t.Helper()
	got, err := io.ReadAll(sr)
	if err != nil || string(got) != want {
		t.Fatalf("ReadAll = (%q, %v), want (%q, nil)", got, err, want)
	}
	// Repeated Read after authenticated FrameClose keeps returning io.EOF until local Close.
	if n, err := sr.Read(make([]byte, 8)); n != 0 || !errors.Is(err, io.EOF) {
		t.Fatalf("Read after FrameClose = (%d, %v), want (0, io.EOF)", n, err)
	}
	if err := sr.Close(); err != nil {
		t.Fatalf("Close after FrameClose: %v", err)
	}
	if n, err := sr.Read(make([]byte, 8)); n != 0 || !errors.Is(err, pqc.ErrClosed) {
		t.Fatalf("Read after FrameClose+Close = (%d, %v), want (0, ErrClosed)", n, err)
	}
}

func TestStreamWriterIdempotentCloseAndPostCloseErrors(t *testing.T) {
	s := cascade.Default()
	alice := mustIdentity(t, s)
	bob := mustIdentity(t, s)
	sp := runIKHandshake(t,
		cascade.ClientConfig{Identity: alice, Peer: cascade.PinnedPeer(bob.PublicKey())},
		cascade.ServerConfig{Identity: bob, Peer: cascade.AnyPeer()},
	)
	var wireBuf bytes.Buffer
	sw, err := sp.iSess.NewWriter(&wireBuf, nil)
	if err != nil {
		t.Fatalf("NewWriter: %v", err)
	}
	if _, err := sw.Write([]byte("hello")); err != nil {
		t.Fatalf("Write: %v", err)
	}
	verifyStreamWriterIdempotentClose(t, sw)

	sr, err := sp.rSess.NewReader(&wireBuf, nil)
	if err != nil {
		t.Fatalf("NewReader: %v", err)
	}
	verifyStreamReaderEOFAndLocalClose(t, sr, "hello")

	sp.iSess.Destroy()
	if err := sw.Close(); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("Close after Session.Destroy = %v, want ErrKeyDestroyed", err)
	}
}

func writeStreamPayloadWithRekey(t *testing.T, sw *cascade.StreamWriter, msg1, msg2 []byte) {
	t.Helper()
	if _, err := sw.Write(msg1); err != nil {
		t.Fatalf("Write msg1: %v", err)
	}
	if err := sw.Rekey(); err != nil {
		t.Fatalf("Rekey 1: %v", err)
	}
	if err := sw.Rekey(); err != nil {
		t.Fatalf("Rekey 2 (idempotent): %v", err)
	}
	if _, err := sw.Write(msg2); err != nil {
		t.Fatalf("Write msg2: %v", err)
	}
	if err := sw.Close(); err != nil {
		t.Fatalf("Close: %v", err)
	}
}

func verifyStreamLockAndSecurity(t *testing.T, sess *cascade.Session, buf *bytes.Buffer, aad []byte) {
	t.Helper()
	if _, err := sess.NewWriter(buf, aad); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("2nd writer err = %v, want ErrInvalidInput", err)
	}
	if _, err := sess.Seal([]byte("x"), nil); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("datagram after stream lock = %v, want ErrInvalidInput", err)
	}
	sec := sess.Security()
	if sec.Has(pqc.AttrPCS) || sec.Has(pqc.AttrINDDollar) {
		t.Fatalf("stream Security must drop AttrPCS and AttrINDDollar: %+v", sec)
	}
}

func TestCascadeStreamModeRekeyLimitsAndModeLock(t *testing.T) {
	s := cascade.Default()
	alice := mustIdentity(t, s)
	bob := mustIdentity(t, s)
	sp := runIKHandshake(t,
		cascade.ClientConfig{Identity: alice, Peer: cascade.PinnedPeer(bob.PublicKey()), Datagram: cascade.DatagramConfig{HeaderMask: true}},
		cascade.ServerConfig{Identity: bob, Peer: cascade.AnyPeer(), Datagram: cascade.DatagramConfig{HeaderMask: true}},
	)

	var i2rBuf, r2iBuf bytes.Buffer
	aad := []byte("stream-aad")
	swI, err := sp.iSess.NewWriterWithConfig(&i2rBuf, aad, cascade.WriterConfig{ChunkSize: 2048})
	if err != nil {
		t.Fatalf("I.NewWriter: %v", err)
	}
	defer swI.Abort()
	verifyStreamLockAndSecurity(t, sp.iSess, &i2rBuf, aad)

	msg1 := bytes.Repeat([]byte("A"), 5000)
	msg2 := []byte("after-rekey")
	writeStreamPayloadWithRekey(t, swI, msg1, msg2)

	srR, err := sp.rSess.NewReaderWithConfig(&i2rBuf, aad, cascade.ReaderConfig{MaxFrameSize: 4096})
	if err != nil {
		t.Fatalf("R.NewReader: %v", err)
	}
	defer srR.Abort()
	if _, err := sp.rSess.NewReader(&i2rBuf, aad); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("2nd reader err = %v, want ErrInvalidInput", err)
	}
	swR, err := sp.rSess.NewWriter(&r2iBuf, aad)
	if err != nil {
		t.Fatalf("R.NewWriter full-duplex: %v", err)
	}
	defer swR.Abort()

	gotAll, err := io.ReadAll(srR)
	if err != nil {
		t.Fatalf("ReadAll: %v", err)
	}
	wantAll := append(append([]byte(nil), msg1...), msg2...)
	if !bytes.Equal(gotAll, wantAll) {
		t.Fatalf("stream plaintext mismatch: got %dB want %dB", len(gotAll), len(wantAll))
	}
	if !sp.rSess.PeerConfirmed() {
		t.Fatal("stream Read did not flip PeerConfirmed on R")
	}
	if _, _, err := sp.rSess.NextPSK(); err != nil {
		t.Fatalf("R.NextPSK after stream Read: %v", err)
	}
}

func TestCascadeStreamMaxFrameSizeAndFIPS64KiBCap(t *testing.T) {
	sFIPS := cascade.NIST()
	alice := mustIdentity(t, sFIPS)
	bob := mustIdentity(t, sFIPS)
	sp := runIKHandshake(t,
		cascade.ClientConfig{Identity: alice, Peer: cascade.PinnedPeer(bob.PublicKey())},
		cascade.ServerConfig{Identity: bob, Peer: cascade.AnyPeer()},
	)
	if _, err := sp.iSess.Seal(make([]byte, 65537), nil); !errors.Is(err, pqc.ErrMessageTooLarge) {
		t.Fatalf("FIPS datagram >64KiB err = %v, want ErrMessageTooLarge", err)
	}
	var buf bytes.Buffer
	if _, err := sp.rSess.NewReaderWithConfig(&buf, nil, cascade.ReaderConfig{MaxFrameSize: 65537}); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("FIPS WithMaxFrameSize(65537) = %v, want ErrInvalidInput", err)
	}
	if _, err := sp.rSess.NewWriterWithConfig(&buf, nil, cascade.WriterConfig{ChunkSize: 65537}); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("FIPS WithChunkSize(65537) = %v, want ErrInvalidInput", err)
	}

	sp2 := runIKHandshake(t,
		cascade.ClientConfig{Identity: alice, Peer: cascade.PinnedPeer(bob.PublicKey())},
		cascade.ServerConfig{Identity: bob, Peer: cascade.AnyPeer()},
	)
	sw, _ := sp2.iSess.NewWriterWithConfig(&buf, nil, cascade.WriterConfig{ChunkSize: 4096})
	_, _ = sw.Write(make([]byte, 4096))
	_ = sw.Close()
	sr, _ := sp2.rSess.NewReaderWithConfig(&buf, nil, cascade.ReaderConfig{MaxFrameSize: 2048})
	if _, err := io.ReadAll(sr); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("oversized peer frame = %v, want ErrOpenFailed", err)
	}
}

func TestCascadeConfigValidationAndBYOB(t *testing.T) {
	s := cascade.Default()
	alice := mustIdentity(t, s)
	bob := mustIdentity(t, s)
	sp := runIKHandshake(t,
		cascade.ClientConfig{Identity: alice, Peer: cascade.PinnedPeer(bob.PublicKey())},
		cascade.ServerConfig{Identity: bob, Peer: cascade.AnyPeer()},
	)
	buf := make([]byte, 256)
	copy(buf, "overlap-test")
	if _, err := sp.iSess.AppendSeal(buf[:0], buf[:12], nil); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("AppendSeal overlap = %v, want ErrInvalidInput", err)
	}
	pkt := mustSeal(t, sp.iSess, []byte("clean"), []byte("aad"))
	copy(buf, pkt)
	if _, _, err := sp.rSess.AppendOpen(buf[:0], buf[:len(pkt)], []byte("aad")); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("AppendOpen overlap = %v, want ErrInvalidInput", err)
	}
}

func runConcurrentReader(t *testing.T, sess *cascade.Session, ch <-chan []byte, opened *int) {
	t.Helper()
	n := 0
	for pkt := range ch {
		ev, pt, err := sess.Open(pkt, []byte("race-aad"))
		if err != nil || ev.Kind != cascade.EventData || string(pt) != "race-msg" {
			t.Errorf("concurrent Open = (%+v, %q, %v)", ev, pt, err)
			break
		}
		n++
	}
	for range ch {
	}
	*opened = n
}

func sendConcurrentBatch(t *testing.T, sess *cascade.Session, ch chan<- []byte, batch int) {
	t.Helper()
	base, rem := batch/4, batch%4
	counts := [4]int{base, base, base, base}
	for i := range rem {
		counts[i]++
	}
	worker := func(n int) func() {
		return func() {
			for range n {
				pkt, err := sess.Seal([]byte("race-msg"), []byte("race-aad"))
				if err != nil {
					t.Errorf("concurrent Seal: %v", err)
					return
				}
				ch <- pkt
			}
		}
	}
	var wg sync.WaitGroup
	wg.Go(worker(counts[0]))
	wg.Go(worker(counts[1]))
	wg.Go(worker(counts[2]))
	wg.Go(worker(counts[3]))
	wg.Wait()
}

func TestConcurrentRaceFuzz(t *testing.T) {
	s := cascade.Default()
	alice := mustIdentity(t, s)
	bob := mustIdentity(t, s)
	sp := runIKHandshake(t,
		cascade.ClientConfig{Identity: alice, Peer: cascade.PinnedPeer(bob.PublicKey()), Datagram: cascade.DatagramConfig{HeaderMask: true}},
		cascade.ServerConfig{Identity: bob, Peer: cascade.AnyPeer(), Datagram: cascade.DatagramConfig{HeaderMask: true}},
	)

	total := 256
	if raw := os.Getenv("PQC_CASCADE_FUZZ_ITERS"); raw != "" {
		if n, err := strconv.Atoi(raw); err == nil && n > 0 {
			total = n
		}
	}
	const batchSize = 64
	i2r := make(chan []byte, batchSize)
	r2i := make(chan []byte, batchSize)
	var openedR, openedI int
	var wg sync.WaitGroup
	wg.Go(func() { runConcurrentReader(t, sp.rSess, i2r, &openedR) })
	wg.Go(func() { runConcurrentReader(t, sp.iSess, r2i, &openedI) })
	wg.Go(func() {
		for rem := total; rem > 0; {
			b := min(rem, batchSize)
			rem -= b
			sendConcurrentBatch(t, sp.iSess, i2r, b)
		}
		close(i2r)
	})
	wg.Go(func() {
		for rem := total; rem > 0; {
			b := min(rem, batchSize)
			rem -= b
			sendConcurrentBatch(t, sp.rSess, r2i, b)
		}
		close(r2i)
	})
	wg.Wait()
	if openedR != total || openedI != total {
		t.Fatalf("full-duplex opened (%d, %d), want (%d, %d)", openedR, openedI, total, total)
	}
}
