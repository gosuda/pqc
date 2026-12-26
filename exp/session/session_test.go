package session

import (
	"bytes"
	"crypto/sha3"
	"encoding/binary"
	"encoding/hex"
	"errors"
	"os"
	"strconv"
	"sync"
	"testing"

	"gosuda.org/pqc"
)

func mustGenerateStatic(t *testing.T, s Suite) *StaticKeyPair {
	t.Helper()
	kp, err := GenerateStaticKey(s)
	if err != nil {
		t.Fatalf("GenerateStaticKey: %v", err)
	}
	t.Cleanup(kp.Destroy)
	return kp
}

func mustNewHandshake(t *testing.T, cfg HandshakeConfig) *Handshake {
	t.Helper()
	hs, err := NewHandshake(cfg)
	if err != nil {
		t.Fatalf("NewHandshake: %v", err)
	}
	t.Cleanup(hs.Destroy)
	return hs
}

func mustFinishHandshake(t *testing.T, hs *Handshake) *Session {
	t.Helper()
	sess, err := hs.Finish()
	if err != nil {
		t.Fatalf("Finish: %v", err)
	}
	t.Cleanup(sess.Destroy)
	return sess
}

func runHandshakePair(t *testing.T, s Suite, pat Pattern, rcfg *RatchetConfig) (*Session, *Session) {
	t.Helper()
	initStatic := mustGenerateStatic(t, s)
	respStatic := mustGenerateStatic(t, s)

	initCfg := HandshakeConfig{
		Suite: s, Pattern: pat, Initiator: true,
		LocalStatic: initStatic, Prologue: []byte("pqnoise-prologue"), Ratchet: rcfg,
	}
	if pat == PatternPQIK {
		initCfg.RemoteStatic = respStatic.PublicKey()
	}
	respCfg := HandshakeConfig{
		Suite: s, Pattern: pat, Initiator: false,
		LocalStatic: respStatic, Prologue: []byte("pqnoise-prologue"), Ratchet: rcfg,
	}
	ihs := mustNewHandshake(t, initCfg)
	rhs := mustNewHandshake(t, respCfg)

	driveHandshakeFlights(t, pat, ihs, rhs)

	iSess := mustFinishHandshake(t, ihs)
	rSess := mustFinishHandshake(t, rhs)
	if !bytes.Equal(iSess.ChannelBinding(), rSess.ChannelBinding()) {
		t.Fatalf("channel binding mismatch")
	}
	if !iSess.RemoteStaticPublicKey().Equal(respStatic.PublicKey()) {
		t.Fatalf("initiator remote static mismatch")
	}
	if !rSess.RemoteStaticPublicKey().Equal(initStatic.PublicKey()) {
		t.Fatalf("responder remote static mismatch")
	}
	return iSess, rSess
}

func exchangeFlight(t *testing.T, sender, receiver *Handshake, payload string) {
	t.Helper()
	msg, err := sender.WriteMessage([]byte(payload))
	if err != nil {
		t.Fatalf("WriteMessage(%s): %v", payload, err)
	}
	got, err := receiver.ReadMessage(msg)
	if err != nil || string(got) != payload {
		t.Fatalf("ReadMessage(%s) = (%q, %v)", payload, got, err)
	}
}

func driveHandshakeFlights(t *testing.T, pat Pattern, ihs, rhs *Handshake) {
	t.Helper()
	exchangeFlight(t, ihs, rhs, "flight-1")
	exchangeFlight(t, rhs, ihs, "flight-2")
	if pat == PatternPQIK {
		return
	}
	exchangeFlight(t, ihs, rhs, "flight-3")
	exchangeFlight(t, rhs, ihs, "flight-4")
}

func mustSeal(t *testing.T, s *Session, pt, aad []byte) []byte {
	t.Helper()
	ct, err := s.Seal(pt, aad)
	if err != nil {
		t.Fatalf("Seal: %v", err)
	}
	return ct
}

func mustOpen(t *testing.T, s *Session, ct, aad []byte) []byte {
	t.Helper()
	got, err := s.Open(ct, aad)
	if err != nil {
		t.Fatalf("Open: %v", err)
	}
	return got
}

func mustOpenFail(t *testing.T, s *Session, ct, aad []byte) {
	t.Helper()
	if _, err := s.Open(ct, aad); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("Open err = %v, want ErrOpenFailed", err)
	}
}

func mustKEMRatchet(t *testing.T, initiator, responder *Session, aad []byte) (reqFrame, respFrame []byte) {
	t.Helper()
	var err error
	reqFrame, err = initiator.StartKEMRatchet(aad)
	if err != nil {
		t.Fatalf("StartKEMRatchet: %v", err)
	}
	respRes, err := responder.Receive(reqFrame, aad)
	if err != nil || respRes.FrameType != FrameKEMRatchetReq || len(respRes.Response) == 0 {
		t.Fatalf("Receive KEMRatchetReq: (%+v, %v)", respRes, err)
	}
	finRes, err := initiator.Receive(respRes.Response, aad)
	if err != nil || finRes.FrameType != FrameKEMRatchetResp {
		t.Fatalf("Receive KEMRatchetResp: (%+v, %v)", finRes, err)
	}
	return reqFrame, respRes.Response
}

func TestHandshakesAndTransportAllSuitesAndPatterns(t *testing.T) {
	suites := []Suite{SuiteXWingAES256GCMCTX(), SuiteMLKEM768AES256GCMCTX()}
	patterns := []Pattern{PatternPQIK, PatternPQXX}
	for _, s := range suites {
		for _, pat := range patterns {
			t.Run(s.Name()+"_"+patName(pat), func(t *testing.T) {
				iSess, rSess := runHandshakePair(t, s, pat, nil)
				verifyBidirectionalTransport(t, iSess, rSess)
			})
		}
	}
}

func patName(p Pattern) string {
	n, _ := p.name()
	return n
}

func verifyBidirectionalTransport(t *testing.T, iSess, rSess *Session) {
	t.Helper()
	aad := []byte("app-aad")
	ct1 := mustSeal(t, iSess, []byte("hello responder"), aad)
	if got := mustOpen(t, rSess, ct1, aad); string(got) != "hello responder" {
		t.Fatalf("rSess Open = %q", got)
	}
	ct2 := mustSeal(t, rSess, []byte("hello initiator"), aad)
	if got := mustOpen(t, iSess, ct2, aad); string(got) != "hello initiator" {
		t.Fatalf("iSess Open = %q", got)
	}

	mustOpenFail(t, rSess, ct1, []byte("wrong"))
	bad := append([]byte(nil), ct2...)
	bad[len(bad)-1] ^= 0x01
	mustOpenFail(t, iSess, bad, aad)
}

// TestForwardSecrecyAndPCSRecovery verifies:
//  1. FS: post-rekey session cannot decrypt prior-epoch ciphertext.
//  2. Non-PCS of symmetric rekey: an attacker cloning live epoch-0 state and observing FrameRekeySym
//     CAN track symmetric rekey into epoch 1 and decrypt epoch-1 traffic.
//  3. PCS of asymmetric KEM ratchet: after one KEM ratchet into epoch 2, even an attacker holding
//     epoch-1 state and decrypting reqFrame CANNOT derive epoch-2 keys or decrypt epoch-2 traffic.
func TestForwardSecrecyAndPCSRecovery(t *testing.T) {
	iSess, rSess := runHandshakePair(t, SuiteXWingAES256GCMCTX(), PatternPQIK, &RatchetConfig{MaxMessagesPerEpoch: 2})
	aad := []byte("ratchet-aad")

	epoch0Msg := mustSeal(t, iSess, []byte("epoch-0 secret"), aad)
	attackerCopy := cloneSessionForTest(rSess)
	defer attackerCopy.Destroy()
	if got := mustOpen(t, attackerCopy, epoch0Msg, aad); string(got) != "epoch-0 secret" {
		t.Fatalf("attacker Open = %q", got)
	}
	if got := mustOpen(t, rSess, epoch0Msg, aad); string(got) != "epoch-0 secret" {
		t.Fatalf("legit Open = %q", got)
	}

	checkSymRekeyFSWithoutPCS(t, pcsCheckArgs{attacker: attackerCopy, iSess: iSess, rSess: rSess, reqFrame: epoch0Msg, aad: aad})

	reqFrame, _ := mustKEMRatchet(t, iSess, rSess, aad)
	if se, re := iSess.Epoch(); se != 2 || re != 2 {
		t.Fatalf("post-KEM-ratchet epochs = (%d, %d), want (2, 2)", se, re)
	}
	verifyAttackerCannotFollowKEMRatchet(t, pcsCheckArgs{
		attacker: attackerCopy, iSess: iSess, rSess: rSess, reqFrame: reqFrame, aad: aad,
	})
}

func checkSymRekeyFSWithoutPCS(t *testing.T, a pcsCheckArgs) {
	t.Helper()
	rekeyFrame, err := a.iSess.SymmetricRekey(a.aad)
	if err != nil {
		t.Fatalf("SymmetricRekey: %v", err)
	}
	if _, err := a.rSess.Receive(rekeyFrame, a.aad); err != nil {
		t.Fatalf("Receive SymmetricRekey: %v", err)
	}
	if _, err := a.attacker.Receive(rekeyFrame, a.aad); err != nil {
		t.Fatalf("attacker Receive SymmetricRekey: %v", err)
	}
	mustOpenFail(t, a.rSess, a.reqFrame, a.aad)
	epoch1Msg := mustSeal(t, a.iSess, []byte("epoch-1 tracked"), a.aad)
	if got := mustOpen(t, a.attacker, epoch1Msg, a.aad); string(got) != "epoch-1 tracked" {
		t.Fatalf("attacker epoch-1 Open = %q", got)
	}
	if got := mustOpen(t, a.rSess, epoch1Msg, a.aad); string(got) != "epoch-1 tracked" {
		t.Fatalf("legit epoch-1 Open = %q", got)
	}
}

type pcsCheckArgs struct {
	attacker *Session
	iSess    *Session
	rSess    *Session
	reqFrame []byte
	aad      []byte
}

func verifyAttackerCannotFollowKEMRatchet(t *testing.T, a pcsCheckArgs) {
	t.Helper()
	// Attacker decrypts reqFrame with epoch-1 key, obtaining public rk_pk (and rotates with an independent fresh ss').
	if _, err := a.attacker.Receive(a.reqFrame, a.aad); err != nil {
		t.Fatalf("attacker inspect reqFrame: %v", err)
	}
	epoch2Msg := mustSeal(t, a.iSess, []byte("post-compromise recovered secret"), a.aad)
	if got := mustOpen(t, a.rSess, epoch2Msg, a.aad); string(got) != "post-compromise recovered secret" {
		t.Fatalf("epoch2 Open = %q", got)
	}
	// Even though attacker is ALSO at epoch 2, its epoch-2 key diverges from legitimate peers!
	if se, re := a.attacker.Epoch(); se != 2 || re != 2 {
		t.Fatalf("attackerCopy epochs = (%d, %d), want (2, 2)", se, re)
	}
	mustOpenFail(t, a.attacker, epoch2Msg, a.aad)
}

func cloneSessionForTest(s *Session) *Session {
	s.mu.Lock()
	defer s.mu.Unlock()
	return &Session{
		suite:          s.suite,
		initiator:      s.initiator,
		ratchetCfg:     s.ratchetCfg,
		channelBinding: s.channelBinding,
		remoteStatic:   s.remoteStatic,
		sendKey:        s.sendKey,
		recvKey:        s.recvKey,
		ratchetCK:      s.ratchetCK,
		sendEpoch:      s.sendEpoch,
		recvEpoch:      s.recvEpoch,
		sendCounter:    s.sendCounter,
		recvWindow:     s.recvWindow,
	}
}

func TestReplayWindowOutOfOrderStrictAndForgedNonPoisoning(t *testing.T) {
	iSess, rSess := runHandshakePair(t, SuiteMLKEM768AES256GCMCTX(), PatternPQXX, &RatchetConfig{ReplayWindow: 64})
	frames := make([][]byte, 70)
	for i := range frames {
		frames[i] = mustSeal(t, iSess, []byte{byte(i)}, nil)
	}

	// Forged frame with artificially high counter must NOT advance or poison the replay window.
	forged := append([]byte(nil), frames[69]...)
	binary.BigEndian.PutUint64(forged[18:26], 999999)
	mustOpenFail(t, rSess, forged, nil)

	// Out-of-order delivery inside 64-window succeeds; duplicates and expired counters fail.
	if got := mustOpen(t, rSess, frames[69], nil); got[0] != 69 {
		t.Fatalf("Open(69) = %v", got)
	}
	mustOpenFail(t, rSess, frames[69], nil)
	if got := mustOpen(t, rSess, frames[6], nil); got[0] != 6 {
		t.Fatalf("Open(6) = %v", got)
	}
	mustOpenFail(t, rSess, frames[6], nil)
	mustOpenFail(t, rSess, frames[5], nil)

	// Strict sequential mode (ReplayWindow: 1) rejects out-of-order frames.
	iStrict, rStrict := runHandshakePair(t, SuiteMLKEM768AES256GCMCTX(), PatternPQIK, &RatchetConfig{ReplayWindow: 1})
	f0 := mustSeal(t, iStrict, []byte("zero"), nil)
	f1 := mustSeal(t, iStrict, []byte("one"), nil)
	if got := mustOpen(t, rStrict, f1, nil); string(got) != "one" {
		t.Fatalf("strict Open(1) = %q", got)
	}
	mustOpenFail(t, rStrict, f0, nil)
}

// detKEMBackend provides a deterministic SHAKE256-derived KEM oracle ONLY for
// reproducing fixed byte-for-byte handshake + ratchet transcript KATs across all platforms.
type detKEMBackend struct {
	counter *uint64
}

type detKEMPub struct {
	raw     [32]byte
	counter *uint64
}

func (p detKEMPub) bytes() []byte { return append([]byte(nil), p.raw[:]...) }

func (p detKEMPub) encapsulate() (ss, ct []byte) {
	*p.counter++
	var cBuf [8]byte
	binary.BigEndian.PutUint64(cBuf[:], *p.counter)
	ctOut := make([]byte, 32)
	x1 := sha3.NewSHAKE256()
	_, _ = x1.Write([]byte("detkem.ct"))
	_, _ = x1.Write(cBuf[:])
	_, _ = x1.Read(ctOut)

	ssOut := make([]byte, 32)
	x2 := sha3.NewSHAKE256()
	_, _ = x2.Write([]byte("detkem.ss"))
	_, _ = x2.Write(p.raw[:])
	_, _ = x2.Write(ctOut)
	_, _ = x2.Read(ssOut)
	return ssOut, ctOut
}

type detKEMPriv struct {
	pub     detKEMPub
	counter *uint64
}

func (k detKEMPriv) public() kemPublicKey { return k.pub }

func (k detKEMPriv) decapsulate(ct []byte) ([]byte, error) {
	if len(ct) != 32 {
		return nil, pqc.ErrInvalidCiphertext
	}
	ssOut := make([]byte, 32)
	x2 := sha3.NewSHAKE256()
	_, _ = x2.Write([]byte("detkem.ss"))
	_, _ = x2.Write(k.pub.raw[:])
	_, _ = x2.Write(ct)
	_, _ = x2.Read(ssOut)
	return ssOut, nil
}

func (k detKEMPriv) destroy() {}

func (b detKEMBackend) generate() (kemPrivateKey, error) {
	*b.counter++
	var cBuf [8]byte
	binary.BigEndian.PutUint64(cBuf[:], *b.counter)
	var pk [32]byte
	x := sha3.NewSHAKE256()
	_, _ = x.Write([]byte("detkem.pk"))
	_, _ = x.Write(cBuf[:])
	_, _ = x.Read(pk[:])
	return detKEMPriv{pub: detKEMPub{raw: pk, counter: b.counter}, counter: b.counter}, nil
}

func (b detKEMBackend) parsePublic(raw []byte) (kemPublicKey, error) {
	if len(raw) != 32 {
		return nil, pqc.ErrInvalidKey
	}
	var pk [32]byte
	copy(pk[:], raw)
	return detKEMPub{raw: pk, counter: b.counter}, nil
}

func (detKEMBackend) pkSize() int { return 32 }
func (detKEMBackend) ctSize() int { return 32 }

// TestDeterministicHandshakeAndRatchetKAT locks down the exact transcript channel-binding
// hash, symmetric rekey ciphertext, and asymmetric KEM ratchet ciphertext for PQIK and PQXX.
func TestDeterministicHandshakeAndRatchetKAT(t *testing.T) {
	gotPQIK := computeDetTranscriptDigest(t, PatternPQIK)
	gotPQXX := computeDetTranscriptDigest(t, PatternPQXX)
	const (
		wantPQIK = "dde587af19581dc5dbf508e2495e60bfa8220f17a5e386bd567513b07a50c14f"
		wantPQXX = "1c8a729fe7886a59856887a7e1c17d842a63afd55e3f9a0f749ef36c893e7b7b"
	)
	if gotPQIK != wantPQIK {
		t.Fatalf("PQIK KAT digest = %s, want %s", gotPQIK, wantPQIK)
	}
	if gotPQXX != wantPQXX {
		t.Fatalf("PQXX KAT digest = %s, want %s", gotPQXX, wantPQXX)
	}
}

func TestSimultaneousKEMRatchetTieBreak(t *testing.T) {
	iSess, rSess := runHandshakePair(t, SuiteMLKEM768AES256GCMCTX(), PatternPQIK, nil)
	iReq, err := iSess.StartKEMRatchet(nil)
	if err != nil {
		t.Fatalf("init StartKEMRatchet: %v", err)
	}
	rReq, err := rSess.StartKEMRatchet(nil)
	if err != nil {
		t.Fatalf("resp StartKEMRatchet: %v", err)
	}
	if _, err := iSess.Receive(rReq, nil); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("initiator concurrent req err = %v, want ErrOpenFailed", err)
	}
	resp, err := rSess.Receive(iReq, nil)
	if err != nil || len(resp.Response) == 0 {
		t.Fatalf("responder yield Receive: %v", err)
	}
	if _, err := iSess.Receive(resp.Response, nil); err != nil {
		t.Fatalf("initiator finish ratchet: %v", err)
	}
	ct := mustSeal(t, iSess, []byte("converged"), nil)
	if got := mustOpen(t, rSess, ct, nil); string(got) != "converged" {
		t.Fatalf("Open post-tiebreak = %q", got)
	}
}

func computeDetTranscriptDigest(t *testing.T, pat Pattern) string {
	t.Helper()
	var ctr uint64
	s := Suite{id: SuiteXWingAES256GCMCTXID, name: "PQSession-XWing-SHAKE256-AES256GCM-CTX", kem: detKEMBackend{counter: &ctr}}
	iSess, rSess := runHandshakePair(t, s, pat, nil)
	aad := []byte("kat-aad")

	ct0 := mustSeal(t, iSess, []byte("kat-msg-0"), aad)
	if got := mustOpen(t, rSess, ct0, aad); string(got) != "kat-msg-0" {
		t.Fatalf("Open 0 = %q", got)
	}
	symRekey, err := iSess.SymmetricRekey(aad)
	if err != nil {
		t.Fatalf("SymmetricRekey: %v", err)
	}
	if _, err := rSess.Receive(symRekey, aad); err != nil {
		t.Fatalf("Receive SymmetricRekey: %v", err)
	}
	req, resp := mustKEMRatchet(t, iSess, rSess, aad)
	ct1 := mustSeal(t, iSess, []byte("kat-msg-1"), aad)
	if got := mustOpen(t, rSess, ct1, aad); string(got) != "kat-msg-1" {
		t.Fatalf("Open 1 = %q", got)
	}

	h := sha3.New256()
	_, _ = h.Write(iSess.ChannelBinding())
	_, _ = h.Write(ct0)
	_, _ = h.Write(symRekey)
	_, _ = h.Write(req)
	_, _ = h.Write(resp)
	_, _ = h.Write(ct1)
	return hex.EncodeToString(h.Sum(nil))
}

func TestHardCeilingDestroyedAndZeroValueSafety(t *testing.T) {
	iSess, rSess := runHandshakePair(t, SuiteMLKEM768AES256GCMCTX(), PatternPQIK, &RatchetConfig{MaxMessagesPerEpoch: 1})
	if iSess.NeedsRatchet() {
		t.Fatalf("NeedsRatchet should be false at counter 0")
	}
	mustSeal(t, iSess, []byte("one"), nil)
	if !iSess.NeedsRatchet() {
		t.Fatalf("NeedsRatchet should be true after 1 message")
	}
	iSess.mu.Lock()
	iSess.sendCounter = HardMaxMessagesPerEpoch
	iSess.mu.Unlock()
	if _, err := iSess.Seal([]byte("overflow"), nil); !errors.Is(err, pqc.ErrMessageTooLarge) {
		t.Fatalf("hard ceiling Seal err = %v, want ErrMessageTooLarge", err)
	}
	rekeyFrame, err := iSess.SymmetricRekey(nil)
	if err != nil {
		t.Fatalf("SymmetricRekey at hard ceiling: %v", err)
	}
	if _, err := rSess.Receive(rekeyFrame, nil); err != nil {
		t.Fatalf("Receive SymmetricRekey after ceiling: %v", err)
	}
	if got := mustOpen(t, rSess, mustSeal(t, iSess, []byte("recovered"), nil), nil); string(got) != "recovered" {
		t.Fatalf("Open after ceiling rekey = %q", got)
	}
	checkDestroyedAndZeroSession(t, iSess)
}

func checkDestroyedAndZeroSession(t *testing.T, s *Session) {
	t.Helper()
	s.Destroy()
	if _, err := s.Seal([]byte("dead"), nil); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("destroyed Seal err = %v, want ErrKeyDestroyed", err)
	}
	var zeroSess Session
	if zeroSess.ChannelBinding() != nil || zeroSess.NeedsRatchet() {
		t.Fatalf("zero Session ChannelBinding/NeedsRatchet should be nil/false")
	}
	if _, err := zeroSess.Seal([]byte("x"), nil); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero Session Seal err = %v, want ErrInvalidKey", err)
	}
}

type roundBarrier struct {
	mu sync.Mutex
	// +checklocks:mu
	cond *sync.Cond
	// +checklocks:mu
	total int
	// +checklocks:mu
	arrived int
	// +checklocks:mu
	gen int
}

func newRoundBarrier(total int) *roundBarrier {
	b := &roundBarrier{total: total}
	b.cond = sync.NewCond(&b.mu)
	return b
}

func (b *roundBarrier) wait() {
	b.mu.Lock()
	defer b.mu.Unlock()
	g := b.gen
	b.arrived++
	if b.arrived == b.total {
		b.arrived = 0
		b.gen++
		b.cond.Broadcast()
		return
	}
	for b.gen == g {
		b.cond.Wait()
	}
}

type fuzzPeer struct {
	sender   *Session
	receiver *Session
}

func fuzzOneMessage(t *testing.T, peer fuzzPeer, id, seq int) bool {
	t.Helper()
	var msg [16]byte
	msg[0] = byte(id)
	binary.BigEndian.PutUint64(msg[8:16], uint64(seq))
	ct, err := peer.sender.Seal(msg[:], nil)
	if err != nil {
		t.Errorf("worker %d Seal %d: %v", id, seq, err)
		return false
	}
	pt, err := peer.receiver.Open(ct, nil)
	if err != nil || !bytes.Equal(pt, msg[:]) {
		t.Errorf("worker %d Open %d: err=%v", id, seq, err)
		return false
	}
	if id == 0 && seq&63 == 0 {
		bad := append([]byte(nil), ct...)
		bad[len(bad)-1] ^= 0xFF
		if _, err := peer.receiver.Open(bad, nil); !errors.Is(err, pqc.ErrOpenFailed) {
			t.Errorf("forged frame err = %v, want ErrOpenFailed", err)
			return false
		}
		_, _ = peer.sender.Epoch()
		_ = peer.sender.NeedsRatchet()
	}
	return true
}

func fuzzRekeyBoth(t *testing.T, iSess, rSess *Session) bool {
	t.Helper()
	f1, err := iSess.SymmetricRekey(nil)
	if err != nil {
		t.Errorf("iSess SymmetricRekey: %v", err)
		return false
	}
	if _, err := rSess.Receive(f1, nil); err != nil {
		t.Errorf("rSess Receive rekey: %v", err)
		return false
	}
	f2, err := rSess.SymmetricRekey(nil)
	if err != nil {
		t.Errorf("rSess SymmetricRekey: %v", err)
		return false
	}
	if _, err := iSess.Receive(f2, nil); err != nil {
		t.Errorf("iSess Receive rekey: %v", err)
		return false
	}
	return true
}

// TestConcurrentRaceFuzz exercises concurrent bidirectional Seal, Open, forged-frame rejection,
// and periodic symmetric rekeying under -race.
// Set PQC_SESSION_FUZZ_ITERS=1000000 for the full 1M-iteration race campaign.
func TestConcurrentRaceFuzz(t *testing.T) {
	iters := 4096
	if raw := os.Getenv("PQC_SESSION_FUZZ_ITERS"); raw != "" {
		if n, err := strconv.Atoi(raw); err == nil && n > 0 {
			iters = n
		}
	}
	if testing.Short() && iters > 1024 {
		iters = 1024
	}
	iSess, rSess := runHandshakePair(t, SuiteMLKEM768AES256GCMCTX(), PatternPQIK, nil)
	const perRoundPerWorker = 16
	rounds := max(iters/(4*perRoundPerWorker), 1)
	bar := newRoundBarrier(4)

	runWorker := func(id int) {
		peer := fuzzPeer{sender: iSess, receiver: rSess}
		if id >= 2 {
			peer = fuzzPeer{sender: rSess, receiver: iSess}
		}
		for r := range rounds {
			for j := range perRoundPerWorker {
				if !fuzzOneMessage(t, peer, id, r*perRoundPerWorker+j) {
					break
				}
			}
			bar.wait()
			if r > 0 && r%16 == 0 {
				if id == 0 {
					fuzzRekeyBoth(t, iSess, rSess)
				}
				bar.wait()
			}
		}
	}
	var wg sync.WaitGroup
	wg.Go(func() { runWorker(0) })
	wg.Go(func() { runWorker(1) })
	wg.Go(func() { runWorker(2) })
	wg.Go(func() { runWorker(3) })
	wg.Wait()
}
