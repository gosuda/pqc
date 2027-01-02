package cascade

import (
	"bytes"
	"encoding/binary"
	"errors"
	"io"
	"sync"
	"testing"
	"time"

	"gosuda.org/pqc"
)

func newWhiteboxSessions(t *testing.T, s Suite, win uint64, headerMask bool) (*Session, *Session) {
	t.Helper()
	alice, err := s.GenerateIdentity()
	if err != nil {
		t.Fatalf("GenerateIdentity alice: %v", err)
	}
	t.Cleanup(alice.Destroy)
	bob, err := s.GenerateIdentity()
	if err != nil {
		t.Fatalf("GenerateIdentity bob: %v", err)
	}
	t.Cleanup(bob.Destroy)

	cli, err := NewClient(ClientConfig{Identity: alice, Peer: PinnedPeer(bob.PublicKey()), Datagram: DatagramConfig{HeaderMask: headerMask, ReplayWindow: int(win)}})
	if err != nil {
		t.Fatalf("NewClient: %v", err)
	}
	defer cli.Destroy()
	srv, err := NewServer(ServerConfig{Identity: bob, Peer: AnyPeer(), Datagram: DatagramConfig{HeaderMask: headerMask, ReplayWindow: int(win)}})
	if err != nil {
		t.Fatalf("NewServer: %v", err)
	}
	defer srv.Destroy()

	f1, _ := cli.WriteFlight(nil, nil)
	_, _ = srv.ReadFlight(f1)
	f2, _ := srv.WriteFlight(nil, nil)
	_, _ = cli.ReadFlight(f2)
	iSess, _, _ := cli.Finish()
	rSess, _, _ := srv.Finish()
	t.Cleanup(iSess.Destroy)
	t.Cleanup(rSess.Destroy)
	return iSess, rSess
}

func setSendSeqForTest(s *Session, seq uint64) {
	s.sendMu.Lock()
	s.send.seq = seq
	s.send.core.SendSeq = seq
	s.sendMu.Unlock()
}

type recvSlotSnapshot struct {
	curSeg          uint64
	hasPrevSeg      bool
	prevSegActive   bool
	chain           [64]byte
	hasPrevEpoch    bool
	prevEpochGrace  uint64
	prevEpochActive bool
}

func snapshotRecvStateForTest(s *Session) recvSlotSnapshot {
	s.recvMu.Lock()
	defer s.recvMu.Unlock()
	return recvSlotSnapshot{
		curSeg:          s.recv.curSlot.core.CurSeg,
		hasPrevSeg:      s.recv.curSlot.core.HasPrevSeg,
		prevSegActive:   s.recv.curSlot.prevSeg.active,
		chain:           s.recv.curSlot.chain,
		hasPrevEpoch:    s.recv.core.HasPrevEpoch,
		prevEpochGrace:  s.recv.core.PrevEpochGraceLeft,
		prevEpochActive: s.recv.prevSlot.core.Active,
	}
}

type whiteboxOpenExpect struct {
	aad    []byte
	wantPT string
	seq    uint64
}

func assertOpenDataSeq(t *testing.T, sess *Session, pkt []byte, exp whiteboxOpenExpect) {
	t.Helper()
	ev, pt, err := sess.Open(pkt, exp.aad)
	if err != nil || string(pt) != exp.wantPT || ev.Seq != exp.seq {
		t.Fatalf("Open = (%+v, %q, %v), want pt=%q seq=%d", ev, pt, err, exp.wantPT, exp.seq)
	}
}

type whiteboxPair struct {
	sender   *Session
	receiver *Session
}

func drainPackets(t *testing.T, pair whiteboxPair, count int, aad []byte) {
	t.Helper()
	for range count {
		pkt, err := pair.sender.Seal([]byte("drain"), aad)
		if err != nil {
			t.Fatalf("Seal drain: %v", err)
		}
		if _, _, err := pair.receiver.Open(pkt, aad); err != nil {
			t.Fatalf("Open drain: %v", err)
		}
	}
}

func verifySpeculativeProbeImmutable(t *testing.T, rSess *Session, pkt, aad []byte) {
	t.Helper()
	forged := append([]byte(nil), pkt...)
	forged[len(forged)-1] ^= 0xFF
	before := snapshotRecvStateForTest(rSess)
	if _, _, err := rSess.Open(forged, aad); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("forged seg1 err = %v, want ErrOpenFailed", err)
	}
	after := snapshotRecvStateForTest(rSess)
	if after.curSeg != 0 || after.chain != before.chain || after.hasPrevSeg {
		t.Fatal("unauthenticated curSeg+1 probe mutated epoch slot state")
	}
}

func TestWhiteboxSegmentBoundaryAndSpeculativeProbe(t *testing.T) {
	iSess, rSess := newWhiteboxSessions(t, Default(), 4, true)
	aad := []byte("seg-aad")

	// Fast-forward seq near 2^18 boundary: seg 0 ends at 262143, seg 1 starts at 262144.
	setSendSeqForTest(iSess, segSizeCore-1)
	pLastSeg0, err := iSess.Seal([]byte("last-seg-0"), aad)
	if err != nil {
		t.Fatalf("Seal last-seg-0: %v", err)
	}
	pFirstSeg1, err := iSess.Seal([]byte("first-seg-1"), aad)
	if err != nil {
		t.Fatalf("Seal first-seg-1: %v", err)
	}

	verifySpeculativeProbeImmutable(t, rSess, pFirstSeg1, aad)

	// Deliver pFirstSeg1 BEFORE pLastSeg0 (out-of-order across 2^18 boundary).
	assertOpenDataSeq(t, rSess, pFirstSeg1, whiteboxOpenExpect{aad: aad, wantPT: "first-seg-1", seq: segSizeCore})
	afterProm := snapshotRecvStateForTest(rSess)
	if afterProm.curSeg != 1 || !afterProm.hasPrevSeg {
		t.Fatal("curSeg did not promote to 1 with active prevSeg")
	}
	assertOpenDataSeq(t, rSess, pLastSeg0, whiteboxOpenExpect{aad: aad, wantPT: "last-seg-0", seq: segSizeCore - 1})

	// Send 4 authenticated packets in curSeg=1 to exhaust PrevSegGraceLeft (win=4).
	drainPackets(t, whiteboxPair{sender: iSess, receiver: rSess}, 4, aad)
	afterDrain := snapshotRecvStateForTest(rSess)
	if afterDrain.hasPrevSeg || afterDrain.prevSegActive {
		t.Fatal("prevSeg was not wiped after ReplayWindow authenticated curSeg packets")
	}
}

func TestWhiteboxPrevEpochGraceExpiration(t *testing.T) {
	iSess, rSess := newWhiteboxSessions(t, Default(), 4, false)
	aad := []byte("ep-grace")

	delayedOld, _ := iSess.Seal([]byte("delayed-old"), aad)
	rInit, _ := iSess.AppendKEMRatchetInit(nil, aad)
	evInit, _, _ := rSess.Open(rInit, aad)
	rResp, _ := rSess.AppendKEMRatchetResp(nil, evInit.RatchetInit, aad)
	_, _, _ = iSess.Open(rResp, aad)

	// First packet under new epoch promotes pendingRecvEpoch -> curEpoch with PrevEpochGraceLeft = 2*4 = 8.
	p0, _ := iSess.Seal([]byte("ep1-0"), aad)
	if _, _, err := rSess.Open(p0, aad); err != nil {
		t.Fatalf("Open ep1-0: %v", err)
	}
	snap := snapshotRecvStateForTest(rSess)
	if !snap.hasPrevEpoch || snap.prevEpochGrace != 8 {
		t.Fatalf("unexpected prevEpoch grace: has=%v left=%d", snap.hasPrevEpoch, snap.prevEpochGrace)
	}
	drainPackets(t, whiteboxPair{sender: iSess, receiver: rSess}, 8, aad)
	afterDrain := snapshotRecvStateForTest(rSess)
	if afterDrain.hasPrevEpoch || afterDrain.prevEpochActive {
		t.Fatal("prevEpoch was not evicted after 2*ReplayWindow curEpoch packets")
	}
	if _, _, err := rSess.Open(delayedOld, aad); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("expired prevEpoch packet = %v, want ErrOpenFailed", err)
	}
}

func forgeRawStreamRekeyFrame(t *testing.T, s *Session, aad []byte) []byte {
	t.Helper()
	s.sendMu.Lock()
	defer s.sendMu.Unlock()
	seq := s.send.streamCore.NextSeq
	inner := []byte{frameCoreRekey}
	ctLen := len(inner) + s.suite.trTagSize()
	frame := make([]byte, 4, 4+ctLen)
	binary.BigEndian.PutUint32(frame[:4], uint32(ctLen))
	frame, err := s.send.seg.seal(frame, inner, buildStreamAAD(seq, aad), seq%segSizeCore)
	if err != nil {
		t.Fatalf("seal second rekey: %v", err)
	}
	return frame
}

func TestWhiteboxStreamConsecutiveWireFrameRekeyRejected(t *testing.T) {
	iSess, rSess := newWhiteboxSessions(t, Default(), DefaultReplayWindow, false)
	var wireBuf bytes.Buffer
	aad := []byte("consec-rekey")

	sw, err := iSess.NewWriter(&wireBuf, aad)
	if err != nil {
		t.Fatalf("NewWriter: %v", err)
	}
	defer sw.Abort()
	if err := sw.Rekey(); err != nil {
		t.Fatalf("Rekey 1: %v", err)
	}
	second := forgeRawStreamRekeyFrame(t, iSess, aad)
	wireBuf.Write(second)

	sr, err := rSess.NewReader(&wireBuf, aad)
	if err != nil {
		t.Fatalf("NewReader: %v", err)
	}
	defer sr.Abort()
	verifySecondRekeyAuthenticates(t, sr, second)
	buf := make([]byte, 16)
	if n, err := sr.Read(buf); n != 0 || !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("consecutive rekey = (%d, %v), want (0, ErrOpenFailed)", n, err)
	}
}

func verifySecondRekeyAuthenticates(t *testing.T, sr *StreamReader, second []byte) {
	t.Helper()
	s := sr.s
	s.recvMu.Lock()
	defer s.recvMu.Unlock()
	first, err := sr.readAndOpenFrameLocked()
	if err != nil || !bytes.Equal(first, []byte{frameCoreRekey}) {
		t.Fatalf("first rekey did not authenticate: %v", err)
	}
	done, n, err := sr.processStreamFrameLocked(nil, first[0], first[1:])
	if done || n != 0 || err != nil {
		t.Fatalf("first rekey rejected: (%t, %d, %v)", done, n, err)
	}
	seq := s.recv.streamCore.NextSeq
	pt, err := s.recv.curSlot.curSeg.open(nil, second[4:], buildStreamAAD(seq, sr.aad), seq%segSizeCore)
	if err != nil || !bytes.Equal(pt, []byte{frameCoreRekey}) {
		t.Fatalf("second rekey ciphertext is invalid: %v", err)
	}
}

type rawFrameSpec struct {
	frameType uint8
	payload   []byte
	aad       []byte
}

func forgeRawDatagramFrame(t *testing.T, s *Session, spec rawFrameSpec) []byte {
	t.Helper()
	if err := s.ensureDatagramMode(); err != nil {
		t.Fatalf("ensureDatagramMode: %v", err)
	}
	s.sendMu.Lock()
	defer s.sendMu.Unlock()
	pkt, err := s.sealDatagramLocked(nil, spec.frameType, spec.payload, spec.aad)
	if err != nil {
		t.Fatalf("sealDatagramLocked(%d): %v", spec.frameType, err)
	}
	return pkt
}

func makeValidRatchetInitPayload(t *testing.T, s *Session, ratchetID uint32) []byte {
	t.Helper()
	outInit, payload, err := s.generateRatchetInitPayload(ratchetID)
	if err != nil {
		t.Fatalf("generateRatchetInitPayload: %v", err)
	}
	outInit.destroy()
	return payload
}

func assertReplayNotMarked(t *testing.T, s *Session, seq uint64, label string) {
	t.Helper()
	s.recvMu.Lock()
	ok := s.recv.curSlot.replay.check(seq)
	s.recvMu.Unlock()
	if !ok {
		t.Fatalf("%s: replay window was mutated for rejected seq=%d", label, seq)
	}
}

func TestWhiteboxRejectedRatchetInitDoesNotConfirmOrMarkReplay(t *testing.T) {
	aad := []byte("atomic-init")
	iSess, rSess := newWhiteboxSessions(t, Default(), DefaultReplayWindow, false)
	if err := rSess.ensureDatagramMode(); err != nil {
		t.Fatalf("rSess ensureDatagramMode: %v", err)
	}
	// Simulate responder already having an active inbound ratchet before PeerConfirmed flips.
	rSess.recvMu.Lock()
	rSess.recv.core.InboundReqActive = true
	rSess.recv.core.InboundRatchetID = 1
	rSess.recvMu.Unlock()

	dupInitPkt := forgeRawDatagramFrame(t, iSess, rawFrameSpec{
		frameType: frameCoreKEMRatchetInit,
		payload:   makeValidRatchetInitPayload(t, iSess, 2),
		aad:       aad,
	})
	if _, _, err := rSess.Open(dupInitPkt, aad); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("rejected duplicate FrameKEMRatchetInit = %v, want ErrOpenFailed", err)
	}
	if rSess.PeerConfirmed() {
		t.Fatal("rejected FrameKEMRatchetInit flipped PeerConfirmed to true")
	}
	assertReplayNotMarked(t, rSess, 0, "rejected duplicate init (unconfirmed)")

	// Also verify genuine duplicate init after a valid init does not mark replay on seq 1.
	i2, r2 := newWhiteboxSessions(t, Default(), DefaultReplayWindow, false)
	init1, err := i2.AppendKEMRatchetInit(nil, aad)
	if err != nil {
		t.Fatalf("AppendKEMRatchetInit: %v", err)
	}
	if _, _, err := r2.Open(init1, aad); err != nil {
		t.Fatalf("Open init1: %v", err)
	}
	init2 := forgeRawDatagramFrame(t, i2, rawFrameSpec{
		frameType: frameCoreKEMRatchetInit,
		payload:   makeValidRatchetInitPayload(t, i2, 2),
		aad:       aad,
	})
	if _, _, err := r2.Open(init2, aad); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("Open duplicate init2 = %v, want ErrOpenFailed", err)
	}
	assertReplayNotMarked(t, r2, 1, "genuine duplicate init2")
}

func TestWhiteboxRejectedRatchetRespIsAtomicAndRejectsPrevSlot(t *testing.T) {
	aad := []byte("atomic-resp")
	iSess, rSess := newWhiteboxSessions(t, Default(), DefaultReplayWindow, false)
	respPayload := make([]byte, 8+iSess.suite.pk0Size()+iSess.suite.ctSize()+confirmTagSize)
	binary.BigEndian.PutUint32(respPayload[0:4], 1)
	binary.BigEndian.PutUint32(respPayload[4:8], 1)

	// Unsolicited FrameKEMRatchetResp on unconfirmed responder must not confirm or mark replay.
	unsolicited := forgeRawDatagramFrame(t, iSess, rawFrameSpec{
		frameType: frameCoreKEMRatchetResp,
		payload:   respPayload,
		aad:       aad,
	})
	if _, _, err := rSess.Open(unsolicited, aad); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("unsolicited FrameKEMRatchetResp = %v, want ErrOpenFailed", err)
	}
	if rSess.PeerConfirmed() {
		t.Fatal("unsolicited FrameKEMRatchetResp flipped PeerConfirmed to true")
	}
	assertReplayNotMarked(t, rSess, 0, "unsolicited resp")

	// Stale prevSlot FrameKEMRatchetResp must be rejected before marking prevSlot replay.
	i2, r2 := newWhiteboxSessions(t, Default(), DefaultReplayWindow, false)
	staleResp := forgeRawDatagramFrame(t, r2, rawFrameSpec{
		frameType: frameCoreKEMRatchetResp,
		payload:   respPayload,
		aad:       aad,
	})
	rInit, _ := i2.AppendKEMRatchetInit(nil, aad)
	evInit, _, _ := r2.Open(rInit, aad)
	rResp, _ := r2.AppendKEMRatchetResp(nil, evInit.RatchetInit, aad)
	_, _, _ = i2.Open(rResp, aad)
	pI, _ := i2.Seal([]byte("ep1-i"), aad)
	_, _, _ = r2.Open(pI, aad)
	pR, _ := r2.Seal([]byte("ep1-r"), aad)
	_, _, _ = i2.Open(pR, aad)

	if _, _, err := i2.Open(staleResp, aad); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("prevSlot FrameKEMRatchetResp = %v, want ErrOpenFailed", err)
	}
	i2.recvMu.Lock()
	prevUnmarked := i2.recv.prevSlot.replay.check(0)
	i2.recvMu.Unlock()
	if !prevUnmarked {
		t.Fatal("rejected prevSlot FrameKEMRatchetResp mutated prevSlot replay window")
	}
}

func TestWhiteboxNextRatchetIDMaxTransportEpoch(t *testing.T) {
	aad := []byte("max-ratchet-id")
	iSess, rSess := newWhiteboxSessions(t, Default(), DefaultReplayWindow, false)
	if err := iSess.ensureDatagramMode(); err != nil {
		t.Fatalf("ensureDatagramMode: %v", err)
	}
	iSess.recvMu.Lock()
	iSess.recv.nextRatchetID = maxTransportEpoch
	iSess.recvMu.Unlock()

	rInit, err := iSess.AppendKEMRatchetInit(nil, aad)
	if err != nil {
		t.Fatalf("AppendKEMRatchetInit at maxTransportEpoch: %v", err)
	}
	evInit, _, err := rSess.Open(rInit, aad)
	if err != nil || evInit.Kind != EventKEMRatchetInit {
		t.Fatalf("Open maxTransportEpoch init = (%+v, %v)", evInit, err)
	}
	if gotID := binary.BigEndian.Uint32(evInit.RatchetInit[:4]); gotID != maxTransportEpoch {
		t.Fatalf("ratchetID = %#x, want %#x", gotID, maxTransportEpoch)
	}
	rResp, err := rSess.AppendKEMRatchetResp(nil, evInit.RatchetInit, aad)
	if err != nil {
		t.Fatalf("AppendKEMRatchetResp: %v", err)
	}
	if _, _, err := iSess.Open(rResp, aad); err != nil {
		t.Fatalf("Open resp: %v", err)
	}
	pI, _ := iSess.Seal([]byte("ep1-i"), aad)
	_, _, _ = rSess.Open(pI, aad)
	pR, _ := rSess.Seal([]byte("ep1-r"), aad)
	_, _, _ = iSess.Open(pR, aad)

	if _, err := iSess.AppendKEMRatchetInit(nil, aad); !errors.Is(err, pqc.ErrStateExhausted) {
		t.Fatalf("AppendKEMRatchetInit after exhaustion = %v, want ErrStateExhausted", err)
	}
}

func appendRawStreamFrame(t *testing.T, buf *bytes.Buffer, s *Session, spec rawFrameSpec) {
	t.Helper()
	s.sendMu.Lock()
	defer s.sendMu.Unlock()
	step := stepStreamSendFrameCore(s.send.streamCore, spec.frameType, true)
	if !step.Accepted {
		t.Fatalf("stepStreamSendFrameCore(%d) rejected: %+v", spec.frameType, step)
	}
	inner := make([]byte, 1+len(spec.payload))
	inner[0] = spec.frameType
	copy(inner[1:], spec.payload)
	streamAAD := buildStreamAAD(step.AssignedSeq, spec.aad)
	ctLen := len(inner) + s.suite.trTagSize()
	frame := make([]byte, 4, 4+ctLen)
	binary.BigEndian.PutUint32(frame[:4], uint32(ctLen))
	var err error
	frame, err = s.send.seg.seal(frame, inner, streamAAD, step.AssignedSeq%segSizeCore)
	if err != nil {
		t.Fatalf("seal stream frame: %v", err)
	}
	s.send.streamCore = step.Next
	buf.Write(frame)
}

func verifyExceedingControlFrameCap(t *testing.T, ft uint8, aad []byte) {
	t.Helper()
	iSess, rSess := newWhiteboxSessions(t, Default(), DefaultReplayWindow, false)
	var wireBuf bytes.Buffer
	sw, _ := iSess.NewWriter(&wireBuf, aad)
	defer sw.Abort()
	for range maxConsecutiveControlFrames + 1 {
		appendRawStreamFrame(t, &wireBuf, iSess, rawFrameSpec{frameType: ft, aad: aad})
	}
	if _, err := sw.Write([]byte("ok")); err != nil {
		t.Fatal(err)
	}
	unread := 4 + 1 + len("ok") + iSess.suite.trTagSize()
	sr, _ := rSess.NewReader(&wireBuf, aad)
	defer sr.Abort()
	out := make([]byte, 8)
	for range 2 {
		if n, err := sr.Read(out); n != 0 || !errors.Is(err, pqc.ErrOpenFailed) {
			t.Fatalf("Read after %d control frames (type=%d) = (%d, %v), want (0, ErrOpenFailed)", maxConsecutiveControlFrames+1, ft, n, err)
		}
	}
	if wireBuf.Len() != unread {
		t.Fatalf("reader consumed the data frame after padding overflow: %d bytes remain, want %d", wireBuf.Len(), unread)
	}
	if err := sr.Close(); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("Close after padding overflow = %v, want ErrOpenFailed", err)
	}
}

func TestWhiteboxStreamConsecutiveControlFrameCap(t *testing.T) {
	aad := []byte("pad-cap")
	// Exactly maxConsecutiveControlFrames (64) padding frames + data succeeds.
	i1, r1 := newWhiteboxSessions(t, Default(), DefaultReplayWindow, false)
	var buf1 bytes.Buffer
	sw1, _ := i1.NewWriter(&buf1, aad)
	defer sw1.Abort()
	for range maxConsecutiveControlFrames {
		appendRawStreamFrame(t, &buf1, i1, rawFrameSpec{frameType: frameCorePadding, payload: []byte{0, 0}, aad: aad})
	}
	if _, err := sw1.Write([]byte("ok")); err != nil {
		t.Fatalf("Write ok: %v", err)
	}
	if err := sw1.Close(); err != nil {
		t.Fatal(err)
	}
	sr1, _ := r1.NewReader(&buf1, aad)
	defer sr1.Abort()
	out, err := io.ReadAll(sr1)
	if err != nil || string(out) != "ok" {
		t.Fatalf("ReadAll after %d padding frames = (%q, %v), want (%q, nil)", maxConsecutiveControlFrames, out, err, "ok")
	}

	// Exceeding maxConsecutiveControlFrames (65) with padding or empty data fails closed.
	verifyExceedingControlFrameCap(t, frameCorePadding, aad)
	verifyExceedingControlFrameCap(t, frameCoreData, aad)
}

type blockingStreamReader struct {
	entered chan struct{}
	release chan struct{}
}

func (r *blockingStreamReader) Read([]byte) (int, error) {
	close(r.entered)
	<-r.release
	return 0, io.EOF
}

func writeStreamConfirmation(t *testing.T, iSess *Session) []byte {
	t.Helper()
	var wireBuf bytes.Buffer
	sw, err := iSess.NewWriter(&wireBuf, nil)
	if err != nil {
		t.Fatalf("NewWriter: %v", err)
	}
	if _, err := sw.Write([]byte("confirm-stream")); err != nil {
		t.Fatalf("Write: %v", err)
	}
	if err := sw.Close(); err != nil {
		t.Fatalf("Close: %v", err)
	}
	return wireBuf.Bytes()
}

func verifyNextPSKAfterStreamClose(t *testing.T, iSess, rSess *Session) {
	t.Helper()
	wantPSK, wantID, err := iSess.NextPSK()
	if err != nil {
		t.Fatalf("I.NextPSK: %v", err)
	}
	wireBytes := writeStreamConfirmation(t, iSess)
	sr, err := rSess.NewReader(bytes.NewReader(wireBytes), nil)
	if err != nil {
		t.Fatalf("NewReader: %v", err)
	}
	if _, err := io.ReadAll(sr); err != nil {
		t.Fatalf("ReadAll: %v", err)
	}
	gotPSK, gotID, err := rSess.NextPSK()
	if err != nil || gotPSK != wantPSK || gotID != wantID {
		t.Fatalf("R.NextPSK after FrameClose = (%v, match=%v/%v), want match", err, gotPSK == wantPSK, gotID == wantID)
	}
}

func verifyNextPSKDuringBlockingStreamRead(t *testing.T) {
	t.Helper()
	i2, r2 := newWhiteboxSessions(t, Default(), DefaultReplayWindow, false)
	blocker := &blockingStreamReader{entered: make(chan struct{}), release: make(chan struct{})}
	sr2, err := r2.NewReader(blocker, nil)
	if err != nil {
		t.Fatalf("NewReader blocker: %v", err)
	}
	var wg sync.WaitGroup
	wg.Go(func() {
		_, _ = sr2.Read(make([]byte, 8))
	})
	<-blocker.entered

	pskDone := make(chan error, 1)
	wg.Go(func() {
		_, _, pErr := r2.NextPSK()
		pskDone <- pErr
	})
	select {
	case pErr := <-pskDone:
		if !errors.Is(pErr, ErrNotConfirmed) {
			t.Fatalf("blocked R.NextPSK = %v, want ErrNotConfirmed", pErr)
		}
	case <-time.After(2 * time.Second):
		close(blocker.release)
		wg.Wait()
		t.Fatal("NextPSK deadlocked waiting on s.recvMu during blocking StreamReader.Read")
	}
	close(blocker.release)
	wg.Wait()
	i2.Destroy()
	r2.Destroy()
	if _, _, err := r2.NextPSK(); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("destroyed R.NextPSK = %v, want ErrKeyDestroyed", err)
	}
}

func TestWhiteboxNextPSKUsesMetaCoreWithoutRecvLock(t *testing.T) {
	iSess, rSess := newWhiteboxSessions(t, Default(), DefaultReplayWindow, false)
	if _, _, err := rSess.NextPSK(); !errors.Is(err, ErrNotConfirmed) {
		t.Fatalf("unconfirmed R.NextPSK = %v, want ErrNotConfirmed", err)
	}
	verifyNextPSKAfterStreamClose(t, iSess, rSess)
	verifyNextPSKDuringBlockingStreamRead(t)
}

func TestWhiteboxDatagramSealCoreMaxSeqFailsClosed(t *testing.T) {
	iSess, _ := newWhiteboxSessions(t, Default(), DefaultReplayWindow, false)
	if err := iSess.ensureDatagramMode(); err != nil {
		t.Fatalf("ensureDatagramMode: %v", err)
	}
	setSendSeqForTest(iSess, maxTransportSeq)
	if _, err := iSess.Seal([]byte("overflow"), nil); !errors.Is(err, pqc.ErrMessageTooLarge) {
		t.Fatalf("Seal at maxTransportSeq = %v, want ErrMessageTooLarge", err)
	}
	iSess.sendMu.Lock()
	failed := iSess.send.failed && iSess.send.core.Failed
	chain := iSess.send.chain
	iSess.sendMu.Unlock()
	if !failed {
		t.Fatal("send state did not fail closed at maxTransportSeq")
	}
	assertAllZero(t, "send.chain", chain[:])
	if _, err := iSess.Seal([]byte("after-overflow"), nil); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("Seal after maxTransportSeq = %v, want ErrKeyDestroyed", err)
	}
}

func TestWhiteboxFailedPendingPromotionDestroysSession(t *testing.T) {
	iSess, rSess := newWhiteboxSessions(t, Default(), DefaultReplayWindow, true)
	aad := []byte("failed-promote")

	rInit, err := iSess.AppendKEMRatchetInit(nil, aad)
	if err != nil {
		t.Fatalf("AppendKEMRatchetInit: %v", err)
	}
	evInit, _, err := rSess.Open(rInit, aad)
	if err != nil {
		t.Fatalf("Open init: %v", err)
	}
	rResp, err := rSess.AppendKEMRatchetResp(nil, evInit.RatchetInit, aad)
	if err != nil {
		t.Fatalf("AppendKEMRatchetResp: %v", err)
	}
	if _, _, err := iSess.Open(rResp, aad); err != nil {
		t.Fatalf("Open resp: %v", err)
	}
	ep1Pkt, err := iSess.Seal([]byte("trigger-promote"), aad)
	if err != nil {
		t.Fatalf("Seal ep1: %v", err)
	}

	// Exhaust rSess send direction so initEpoch fails during pending epoch promotion.
	setSendSeqForTest(rSess, maxTransportSeq)
	if _, err := rSess.Seal([]byte("exhaust"), aad); !errors.Is(err, pqc.ErrMessageTooLarge) {
		t.Fatalf("exhaust rSess send = %v, want ErrMessageTooLarge", err)
	}

	if _, _, err := rSess.Open(ep1Pkt, aad); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("Open with failing promotion = %v, want ErrKeyDestroyed", err)
	}
	verifyFailedPromotionDestroyedAll(t, rSess, ep1Pkt, aad)
}

func verifyFailedPromotionDestroyedAll(t *testing.T, rSess *Session, ep1Pkt, aad []byte) {
	t.Helper()
	assertSessionZeroed(t, rSess)
	verifyFailedPromotionFlags(t, rSess)
	verifyFailedPromotionRejectsOps(t, rSess, ep1Pkt, aad)
}

func verifyFailedPromotionFlags(t *testing.T, rSess *Session) {
	t.Helper()
	rSess.recvMu.Lock()
	rSess.sendMu.Lock()
	rSess.metaMu.RLock()
	destroyedAll := rSess.destroyed && rSess.destroyedAtomic.Load() &&
		rSess.metaCore.Failed && rSess.send.core.Failed && rSess.recv.core.Failed &&
		!rSess.recv.pendingSendActive
	pendChain := rSess.recv.pendingSendChain
	pendHP := rSess.recv.pendingSendHPKey
	rSess.metaMu.RUnlock()
	rSess.sendMu.Unlock()
	rSess.recvMu.Unlock()
	if !destroyedAll {
		t.Fatal("failed pending promotion did not atomically destroy send, recv, and metaCore")
	}
	assertAllZero(t, "pendingSendChain", pendChain[:])
	assertAllZero(t, "pendingSendHPKey", pendHP[:])
}

func verifyFailedPromotionRejectsOps(t *testing.T, rSess *Session, ep1Pkt, aad []byte) {
	t.Helper()
	if rSess.PeerConfirmed() {
		t.Fatal("PeerConfirmed remained true after failed promotion")
	}
	if psk, id, err := rSess.NextPSK(); !errors.Is(err, pqc.ErrKeyDestroyed) || psk != ([32]byte{}) || id != ([8]byte{}) {
		t.Fatalf("NextPSK after failed promotion = (%v, zero=%v/%v)", err, psk == [32]byte{}, id == [8]byte{})
	}
	if _, err := rSess.Seal([]byte("after"), aad); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("Seal after failed promotion = %v, want ErrKeyDestroyed", err)
	}
	if _, _, err := rSess.Open(ep1Pkt, aad); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("Open after failed promotion = %v, want ErrKeyDestroyed", err)
	}
}

func TestWhiteboxRejectedCoreStepDoesNotMutateSlot(t *testing.T) {
	_, rSess := newWhiteboxSessions(t, Default(), 4, false)
	if err := rSess.ensureDatagramMode(); err != nil {
		t.Fatalf("ensureDatagramMode: %v", err)
	}
	rSess.recvMu.Lock()
	defer rSess.recvMu.Unlock()
	verifyRejectedSlotMatch(t, rSess, matchedPacket{kind: slotKindPrev, slot: &rSess.recv.curSlot, epoch: 0, pktSeq: 7}, "stepDatagramEpochAuthCore")
	verifyRejectedSlotMatch(t, rSess, matchedPacket{kind: slotKindPending, slot: &rSess.recv.curSlot, epoch: 0, pktSeq: 8}, "stepDatagramPromotePendingCore")
	verifyRejectedInactiveSlot(t, rSess, 9)
}

// +checklocks:rSess.recvMu
func verifyRejectedSlotMatch(t *testing.T, rSess *Session, m matchedPacket, label string) {
	t.Helper()
	beforeCore := rSess.recv.curSlot.core
	if ok, err := rSess.commitSlotMatchLocked(m); ok || !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("%s rejected = (%v, %v), want (false, ErrOpenFailed)", label, ok, err)
	}
	if rSess.recv.curSlot.core != beforeCore || !rSess.recv.curSlot.replay.check(m.pktSeq) {
		t.Fatalf("rejected %s mutated slot core or replay window", label)
	}
}

// +checklocks:rSess.recvMu
func verifyRejectedInactiveSlot(t *testing.T, rSess *Session, seq uint64) {
	t.Helper()
	savedRecvCore := rSess.recv.core
	rSess.recv.curSlot.core.Active = false
	m := matchedPacket{kind: slotKindCur, slot: &rSess.recv.curSlot, epoch: 0, pktSeq: seq}
	if ok, err := rSess.commitSlotMatchLocked(m); ok || !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("rejected inactive slot step = (%v, %v), want (false, ErrOpenFailed)", ok, err)
	}
	if rSess.recv.core != savedRecvCore || !rSess.recv.curSlot.replay.check(seq) {
		t.Fatal("rejected stepEpochRecvOpenCore mutated session core or replay window")
	}
}

func TestWhiteboxFailedInitiatorRatchetCommitDestroysSession(t *testing.T) {
	iSess, rSess := newWhiteboxSessions(t, Default(), DefaultReplayWindow, true)
	aad := []byte("failed-init-commit")

	rInit, err := iSess.AppendKEMRatchetInit(nil, aad)
	if err != nil {
		t.Fatalf("AppendKEMRatchetInit: %v", err)
	}
	evInit, _, err := rSess.Open(rInit, aad)
	if err != nil {
		t.Fatalf("Open init: %v", err)
	}
	rResp, err := rSess.AppendKEMRatchetResp(nil, evInit.RatchetInit, aad)
	if err != nil {
		t.Fatalf("AppendKEMRatchetResp: %v", err)
	}

	// Exhaust iSess send direction so send.initEpoch fails inside applyInitiatorRatchetCommitLocked.
	setSendSeqForTest(iSess, maxTransportSeq)
	if _, err := iSess.Seal([]byte("exhaust"), aad); !errors.Is(err, pqc.ErrMessageTooLarge) {
		t.Fatalf("exhaust iSess send = %v, want ErrMessageTooLarge", err)
	}

	if _, _, err := iSess.Open(rResp, aad); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("Open with failing initiator ratchet commit = %v, want ErrKeyDestroyed", err)
	}
	verifyFailedInitiatorCommitDestroyedAll(t, iSess, rResp, aad)
}

func verifyFailedInitiatorCommitDestroyedAll(t *testing.T, iSess *Session, rResp, aad []byte) {
	t.Helper()
	assertSessionZeroed(t, iSess)
	iSess.recvMu.Lock()
	iSess.sendMu.Lock()
	iSess.metaMu.RLock()
	destroyedAll := iSess.destroyed && iSess.destroyedAtomic.Load() &&
		iSess.metaCore.Failed && iSess.send.core.Failed && iSess.recv.core.Failed &&
		!iSess.recv.outbound.active && !iSess.recv.pendingSlot.core.Active
	iSess.metaMu.RUnlock()
	iSess.sendMu.Unlock()
	iSess.recvMu.Unlock()
	if !destroyedAll {
		t.Fatal("failed initiator ratchet commit did not atomically destroy session and outbound ratchet")
	}
	verifyFailedPromotionRejectsOps(t, iSess, rResp, aad)
}
