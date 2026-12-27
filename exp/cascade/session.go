package cascade

import (
	"encoding/binary"
	"math"
	"sync"

	"gosuda.org/pqc"
	"gosuda.org/pqc/exp/internal/slicealias"
)

type pendingRatchet struct {
	active    bool
	ratchetID uint32
	initBody  []byte
	eph0      classicalEph
	ephPQ     []any // zeroize:callback-destroy
}

func (pr *pendingRatchet) clear(stages []StageKEM) {
	pqc.ClearBytes(pr.initBody)
	pr.initBody = nil
	pr.eph0.destroy()
	for i, sk := range pr.ephPQ {
		if sk != nil && i < len(stages) {
			stages[i].DestroyKey(sk) // zeroize:callback-destroy
		}
		pr.ephPQ[i] = nil
	}
	pr.ephPQ, pr.active, pr.ratchetID = nil, false, 0
}

// Session carries directional CascadePQS transport keys, 128-packet anti-replay state,
// unilateral symmetric rekeying, and cascaded KEM ratcheting.
type Session struct {
	mu sync.Mutex
	// +checklocks:mu
	initialized, destroyed, initiator bool
	// +checklocks:mu
	suite Suite
	// +checklocks:mu
	i2r, r2i [32]byte
	// +checklocks:mu
	core pqsTransportState
	// +checklocks:mu
	replay replayWindow
	// +checklocks:mu
	nextRatchetID uint32
	// +checklocks:mu
	pending pendingRatchet
}

type sessionInit struct {
	suite     Suite
	initiator bool
	i2r, r2i  [32]byte
	core      pqsTransportState
}

func newSession(cfg sessionInit) *Session {
	return &Session{
		initialized: true, suite: cfg.suite.clone(), initiator: cfg.initiator,
		i2r: cfg.i2r, r2i: cfg.r2i, core: cfg.core,
		replay: newReplayWindow(DefaultReplayWindow), nextRatchetID: 1,
	}
}

// Suite returns the Suite bound to s.
func (s *Session) Suite() Suite {
	if s == nil {
		return Suite{}
	}
	s.mu.Lock()
	defer s.mu.Unlock()
	return s.suite
}

// SendEpoch returns the current outbound epoch.
func (s *Session) SendEpoch() uint32 {
	if s == nil {
		return 0
	}
	s.mu.Lock()
	defer s.mu.Unlock()
	return s.core.SendEpoch
}

// RecvEpoch returns the current inbound epoch.
func (s *Session) RecvEpoch() uint32 {
	if s == nil {
		return 0
	}
	s.mu.Lock()
	defer s.mu.Unlock()
	return s.core.RecvEpoch
}

// RatchetEpoch returns the bilateral KEM ratchet epoch (independent of unilateral SymRekey epochs).
func (s *Session) RatchetEpoch() uint32 {
	if s == nil {
		return 0
	}
	s.mu.Lock()
	defer s.mu.Unlock()
	return s.core.RatchetEpoch
}

// Destroy wipes all directional transport keys and pending ratchet keys.
func (s *Session) Destroy() {
	if s == nil {
		return
	}
	s.mu.Lock()
	defer s.mu.Unlock()
	s.destroyLocked()
}

// +checklocks:s.mu
func (s *Session) destroyLocked() {
	if s.destroyed {
		return
	}
	pqc.ClearBytes(s.i2r[:])
	pqc.ClearBytes(s.r2i[:])
	s.pending.clear(s.suite.stages)
	s.core.RatchetPending, s.core.PendingRatchetID, s.core.Failed, s.destroyed = false, 0, true, true
}

// +checklocks:s.mu
func (s *Session) checkAliveLocked() error {
	if !s.initialized || !s.suite.valid() {
		return pqc.ErrInvalidKey
	}
	if s.destroyed || s.core.Failed {
		return pqc.ErrKeyDestroyed
	}
	return nil
}

// +checklocks:s.mu
func (s *Session) sendDirAndKeyLocked() (uint8, *[32]byte) {
	if s.initiator {
		return 0, &s.i2r
	}
	return 1, &s.r2i
}

// +checklocks:s.mu
func (s *Session) recvDirAndKeyLocked() (uint8, *[32]byte) {
	if s.initiator {
		return 1, &s.r2i
	}
	return 0, &s.i2r
}

type gpctHeader struct {
	suiteID                 pqc.SuiteID
	frameType               uint8
	epoch, ratchetID, ctLen uint32
	seq                     uint64
}

func (h gpctHeader) encode() [TransportHeaderSize]byte {
	var out [TransportHeaderSize]byte
	out[0], out[1], out[2], out[3], out[4] = 'G', 'P', 'C', 'T', WireVersion
	binary.BigEndian.PutUint16(out[5:7], uint16(h.suiteID))
	out[7] = h.frameType
	binary.BigEndian.PutUint32(out[8:12], h.epoch)
	binary.BigEndian.PutUint64(out[12:20], h.seq)
	binary.BigEndian.PutUint32(out[22:26], h.ratchetID)
	binary.BigEndian.PutUint32(out[26:30], h.ctLen)
	return out
}

func parseGPCTHeader(frame []byte, wantSuite pqc.SuiteID) (gpctHeader, error) {
	if len(frame) < TransportHeaderSize || string(frame[:4]) != "GPCT" {
		return gpctHeader{}, pqc.ErrOpenFailed
	}
	if frame[4] != WireVersion {
		return gpctHeader{}, pqc.ErrUnsupportedSuite
	}
	gotSuite := pqc.SuiteID(binary.BigEndian.Uint16(frame[5:7]))
	if gotSuite != wantSuite {
		return gpctHeader{}, pqc.ErrSuiteMismatch
	}
	if binary.BigEndian.Uint16(frame[20:22]) != 0 {
		return gpctHeader{}, pqc.ErrOpenFailed
	}
	return gpctHeader{
		suiteID: gotSuite, frameType: frame[7], epoch: binary.BigEndian.Uint32(frame[8:12]),
		seq: binary.BigEndian.Uint64(frame[12:20]), ratchetID: binary.BigEndian.Uint32(frame[22:26]),
		ctLen: binary.BigEndian.Uint32(frame[26:30]),
	}, nil
}

func buildFrameAAD(hdr30 *[TransportHeaderSize]byte, userAAD []byte) []byte {
	var lp [8]byte
	binary.BigEndian.PutUint64(lp[:], uint64(len(userAAD)))
	out := make([]byte, 0, TransportHeaderSize+8+len(userAAD))
	out = append(out, hdr30[:]...)
	out = append(out, lp[:]...)
	return append(out, userAAD...)
}

type frameSpec struct {
	frameType uint8
	ratchetID uint32
}

// Seal encrypts and frames plaintext as a GPCT FrameData packet.
func (s *Session) Seal(plaintext, aad []byte) ([]byte, error) {
	return s.AppendSeal(nil, plaintext, aad)
}

// AppendSeal encrypts and appends a GPCT FrameData packet to dst.
func (s *Session) AppendSeal(dst, plaintext, aad []byte) ([]byte, error) {
	if s == nil {
		return nil, pqc.ErrInvalidKey
	}
	s.mu.Lock()
	defer s.mu.Unlock()
	return s.appendSealFrameLocked(dst, frameSpec{frameType: FrameData}, plaintext, aad)
}

func checkSealBounds(dst, plaintext, aad []byte, overhead int) (int, error) {
	if len(plaintext) > math.MaxInt-overhead {
		return 0, pqc.ErrMessageTooLarge
	}
	needed := overhead + len(plaintext)
	if len(dst) > math.MaxInt-needed {
		return 0, pqc.ErrMessageTooLarge
	}
	if outRegion, willReuse := slicealias.ProspectiveAppend(dst, needed); willReuse {
		if slicealias.AnyOverlap(outRegion, plaintext) || slicealias.AnyOverlap(outRegion, aad) {
			return 0, pqc.ErrInvalidInput
		}
	}
	return needed, nil
}

// +checklocks:s.mu
func (s *Session) failStepLocked(res pqsTransportStep, fallback error) error {
	if res.ZeroizeSecrets && res.Next.Failed {
		s.destroyLocked()
	}
	if fallback != nil {
		return fallback
	}
	if res.ErrCode == errPQSOverflow {
		return pqc.ErrMessageTooLarge
	}
	return pqc.ErrOpenFailed
}

// +checklocks:s.mu
func (s *Session) prepareSealLocked(dst, plaintext, aad []byte) (nonceLen, tagSz, needed int, err error) {
	if err = s.checkAliveLocked(); err != nil {
		return 0, 0, 0, err
	}
	if s.core.SendSeq == maxTransportSeq {
		res := stepTransportSealCore(s.core, false)
		s.core = res.Next
		return 0, 0, 0, s.failStepLocked(res, pqc.ErrMessageTooLarge)
	}
	var maxPT uint64
	nonceLen, tagSz, maxPT, err = aeadSizes(s.suite.aead)
	if err != nil {
		return 0, 0, 0, err
	}
	if uint64(len(plaintext)) > maxPT {
		return 0, 0, 0, pqc.ErrMessageTooLarge
	}
	needed, err = checkSealBounds(dst, plaintext, aad, TransportHeaderSize+tagSz)
	return nonceLen, tagSz, needed, err
}

// +checklocks:s.mu
func (s *Session) appendSealFrameLocked(dst []byte, spec frameSpec, plaintext, aad []byte) ([]byte, error) {
	nonceLen, tagSz, needed, err := s.prepareSealLocked(dst, plaintext, aad)
	if err != nil {
		return nil, err
	}
	origLen := len(dst)
	hdr := gpctHeader{
		suiteID: s.suite.id, frameType: spec.frameType, epoch: s.core.SendEpoch,
		seq: s.core.SendSeq, ratchetID: spec.ratchetID, ctLen: uint32(len(plaintext) + tagSz), //nolint:gosec // bounded above by maxPT
	}.encode()
	dir, key := s.sendDirAndKeyLocked()
	nonce := deriveFrameNonce(dir, key, s.core.SendEpoch, s.core.SendSeq, nonceLen)
	defer pqc.ClearBytes(nonce)

	if cap(dst)-origLen < needed {
		grown := make([]byte, origLen, origLen+needed)
		copy(grown, dst)
		dst = grown
	}
	dst = append(dst, hdr[:]...)
	sealed, err := aeadCtx{id: s.suite.aead, key: key, nonce: nonce}.seal(dst, plaintext, buildFrameAAD(&hdr, aad))
	res := stepTransportSealCore(s.core, err == nil)
	s.core = res.Next
	if !res.Accepted {
		if res.ZeroizeSecrets {
			pqc.ClearBytes(dst[origLen:])
		}
		return nil, s.failStepLocked(res, err)
	}
	return sealed, nil
}

// Open verifies and decrypts a GPCT FrameData (or FrameSymRekey) packet.
func (s *Session) Open(frame, aad []byte) ([]byte, error) {
	return s.AppendOpen(nil, frame, aad)
}

type frameExpect struct {
	allowDataOrRekey, checkRatchetID bool
	exactType                        uint8
	wantRatchetID                    uint32
	exactPTLen, minPTLen             int // exactPTLen >= 0 exact; minPTLen > 0 minimum
}

func validateDataOrRekeyFrame(hdr gpctHeader, ptLen int) error {
	if hdr.frameType != FrameData && hdr.frameType != FrameSymRekey {
		return pqc.ErrOpenFailed
	}
	if hdr.ratchetID != 0 || (hdr.frameType == FrameSymRekey && ptLen != 0) {
		return pqc.ErrOpenFailed
	}
	return nil
}

func validateExactFrame(hdr gpctHeader, ptLen int, exp frameExpect) error {
	if hdr.frameType != exp.exactType {
		return pqc.ErrOpenFailed
	}
	if exp.checkRatchetID && hdr.ratchetID != exp.wantRatchetID {
		return pqc.ErrOpenFailed
	}
	if (exp.exactPTLen >= 0 && ptLen != exp.exactPTLen) || (exp.minPTLen > 0 && ptLen < exp.minPTLen) {
		return pqc.ErrOpenFailed
	}
	return nil
}

func validateFrameExpect(hdr gpctHeader, ptLen int, exp frameExpect) error {
	if exp.allowDataOrRekey {
		return validateDataOrRekeyFrame(hdr, ptLen)
	}
	return validateExactFrame(hdr, ptLen, exp)
}

func checkOpenAlias(dst, frame, aad []byte, ptLen int) error {
	if len(dst) > math.MaxInt-ptLen {
		return pqc.ErrMessageTooLarge
	}
	if outRegion, willReuse := slicealias.ProspectiveAppend(dst, ptLen); willReuse {
		if slicealias.AnyOverlap(outRegion, frame) || slicealias.AnyOverlap(outRegion, aad) {
			return pqc.ErrInvalidInput
		}
	}
	return nil
}

func rotateSymKey(dir uint8, key *[32]byte, epoch uint32, zeroize bool) {
	next := deriveSymRekey(dir, key, epoch)
	if zeroize {
		pqc.ClearBytes(key[:])
	}
	*key = next
	pqc.ClearBytes(next[:])
}

// AppendOpen verifies and decrypts a GPCT FrameData (or FrameSymRekey) packet, appending plaintext to dst.
func (s *Session) AppendOpen(dst, frame, aad []byte) ([]byte, error) {
	if s == nil {
		return nil, pqc.ErrInvalidKey
	}
	s.mu.Lock()
	defer s.mu.Unlock()
	ft, _, out, err := s.appendOpenFrameLocked(dst, frame, aad, frameExpect{allowDataOrRekey: true, exactPTLen: -1})
	if err != nil {
		return nil, err
	}
	if ft == FrameSymRekey {
		oldEpoch := s.core.RecvEpoch
		rk := stepSymRekeyRecvCore(s.core)
		s.core = rk.Next
		if !rk.Accepted {
			return nil, s.failStepLocked(rk, pqc.ErrMessageTooLarge)
		}
		dir, key := s.recvDirAndKeyLocked()
		rotateSymKey(dir, key, oldEpoch, rk.ZeroizeSecrets)
		s.replay.reset()
	}
	return out, nil
}

// +checklocks:s.mu
func (s *Session) validateOpenHeaderLocked(frame []byte, exp frameExpect) (gpctHeader, int, int, bool, error) {
	hdr, err := parseGPCTHeader(frame, s.suite.id)
	if err != nil {
		return gpctHeader{}, 0, 0, false, err
	}
	nonceLen, tagSz, _, err := aeadSizes(s.suite.aead)
	if err != nil {
		return gpctHeader{}, 0, 0, false, pqc.ErrOpenFailed
	}
	if int(hdr.ctLen) < tagSz || len(frame) != TransportHeaderSize+int(hdr.ctLen) {
		return gpctHeader{}, 0, 0, false, pqc.ErrOpenFailed
	}
	ptLen := int(hdr.ctLen) - tagSz
	if err := validateFrameExpect(hdr, ptLen, exp); err != nil {
		return gpctHeader{}, 0, 0, false, err
	}
	alreadySeen := !s.replay.check(hdr.seq)
	if hdr.epoch != s.core.RecvEpoch || isReplayWindowRejected(s.core.ReplayInitialized, s.core.ReplayHighest, hdr.seq, alreadySeen) {
		res := stepTransportOpenCore(s.core, pqsOpenInput{Epoch: hdr.epoch, Seq: hdr.seq, AlreadySeen: alreadySeen, AEADOK: false})
		s.core = res.Next
		return gpctHeader{}, 0, 0, false, pqc.ErrOpenFailed
	}
	return hdr, nonceLen, ptLen, alreadySeen, nil
}

// +checklocks:s.mu
func (s *Session) appendOpenFrameLocked(dst, frame, aad []byte, exp frameExpect) (frameType uint8, ratchetID uint32, out []byte, err error) {
	if err := s.checkAliveLocked(); err != nil {
		return 0, 0, nil, err
	}
	hdr, nonceLen, ptLen, alreadySeen, err := s.validateOpenHeaderLocked(frame, exp)
	if err != nil {
		return 0, 0, nil, err
	}
	if err := checkOpenAlias(dst, frame, aad, ptLen); err != nil {
		return 0, 0, nil, err
	}
	var hdrBytes [TransportHeaderSize]byte
	copy(hdrBytes[:], frame[:TransportHeaderSize])
	dir, key := s.recvDirAndKeyLocked()
	nonce := deriveFrameNonce(dir, key, hdr.epoch, hdr.seq, nonceLen)
	defer pqc.ClearBytes(nonce)

	origLen := len(dst)
	out, err = aeadCtx{id: s.suite.aead, key: key, nonce: nonce}.open(dst, frame[TransportHeaderSize:], buildFrameAAD(&hdrBytes, aad))
	res := stepTransportOpenCore(s.core, pqsOpenInput{Epoch: hdr.epoch, Seq: hdr.seq, AlreadySeen: alreadySeen, AEADOK: err == nil})
	s.core = res.Next
	if !res.Accepted {
		if res.ZeroizeSecrets && cap(dst)-origLen >= ptLen {
			pqc.ClearBytes(dst[origLen : origLen+ptLen])
		}
		return 0, 0, nil, pqc.ErrOpenFailed
	}
	s.replay.mark(hdr.seq)
	return hdr.frameType, hdr.ratchetID, out, nil
}

// SymRekey emits an authenticated FrameSymRekey packet and unilaterally rotates the outbound key.
func (s *Session) SymRekey(aad []byte) ([]byte, error) {
	if s == nil {
		return nil, pqc.ErrInvalidKey
	}
	s.mu.Lock()
	defer s.mu.Unlock()
	if err := s.checkAliveLocked(); err != nil {
		return nil, err
	}
	if s.core.SendEpoch == maxTransportEpoch {
		res := stepSymRekeySendCore(s.core, false)
		s.core = res.Next
		return nil, s.failStepLocked(res, pqc.ErrMessageTooLarge)
	}
	frame, err := s.appendSealFrameLocked(nil, frameSpec{frameType: FrameSymRekey}, nil, aad)
	oldEpoch := s.core.SendEpoch
	res := stepSymRekeySendCore(s.core, err == nil)
	s.core = res.Next
	if !res.Accepted {
		return nil, s.failStepLocked(res, err)
	}
	dir, key := s.sendDirAndKeyLocked()
	rotateSymKey(dir, key, oldEpoch, res.ZeroizeSecrets)
	return frame, nil
}

func generateRatchetEphemerals(suite Suite) (classicalEph, []any, []byte, error) {
	eph0, err := generateClassicalEph(suite.classical)
	if err != nil {
		return classicalEph{}, nil, nil, err
	}
	ephPQ := make([]any, len(suite.stages))
	body := make([]byte, 0, suite.publicKeyRawSize())
	body = append(body, eph0.pk...)
	for i, st := range suite.stages {
		pk, sk, err := st.GenerateKey()
		if err != nil {
			eph0.destroy()
			for j := range i {
				suite.stages[j].DestroyKey(ephPQ[j])
			}
			pqc.ClearBytes(body)
			return classicalEph{}, nil, nil, err
		}
		ephPQ[i] = sk
		body = append(body, pk...)
	}
	return eph0, ephPQ, body, nil
}

// +checklocks:s.mu
func (s *Session) checkRatchetReadyLocked() error {
	if err := s.checkAliveLocked(); err != nil {
		return err
	}
	if s.core.SendEpoch == maxTransportEpoch || s.core.RecvEpoch == maxTransportEpoch || s.core.RatchetEpoch == maxTransportEpoch {
		return pqc.ErrMessageTooLarge
	}
	return nil
}

// +checklocks:s.mu
func (s *Session) clearPendingLocked() {
	s.pending.clear(s.suite.stages)
	s.core.RatchetPending, s.core.PendingRatchetID = false, 0
}

// InitiateKEMRatchet generates fresh ephemeral stage keypairs and emits a FrameKEMRatchetInit frame.
func (s *Session) InitiateKEMRatchet(aad []byte) ([]byte, error) {
	if s == nil {
		return nil, pqc.ErrInvalidKey
	}
	s.mu.Lock()
	defer s.mu.Unlock()
	if err := s.checkRatchetReadyLocked(); err != nil {
		return nil, err
	}
	if s.nextRatchetID == math.MaxUint32 || s.nextRatchetID == 0 {
		return nil, pqc.ErrMessageTooLarge
	}

	s.clearPendingLocked()
	eph0, ephPQ, body, err := generateRatchetEphemerals(s.suite)
	if err != nil {
		return nil, err
	}
	rid := s.nextRatchetID
	s.nextRatchetID++
	pending := pendingRatchet{active: true, ratchetID: rid, initBody: body, eph0: eph0, ephPQ: ephPQ}
	frame, err := s.appendSealFrameLocked(nil, frameSpec{frameType: FrameKEMRatchetInit, ratchetID: rid}, body, aad)
	if err != nil {
		pending.clear(s.suite.stages)
		return nil, err
	}
	initRes := stepKEMRatchetInitCore(s.core, rid)
	if !initRes.Accepted {
		pending.clear(s.suite.stages)
		return nil, pqc.ErrMessageTooLarge
	}
	s.core, s.pending = initRes.Next, pending
	return frame, nil
}

func splitPeerRatchetPKs(suite Suite, body []byte) ([]byte, [][]byte) {
	pk0Len := suite.classical.PublicKeySize()
	peerPK0 := body[:pk0Len]
	peerStagePKs := make([][]byte, len(suite.stages))
	off := pk0Len
	for i, st := range suite.stages {
		peerStagePKs[i] = body[off : off+st.PublicKeySize]
		off += st.PublicKeySize
	}
	return peerPK0, peerStagePKs
}

type ratchetEncapState struct {
	ck, k0    *[32]byte
	n0, re0PK []byte
	nonceLen  int
}

// +checklocks:s.mu
func (s *Session) sealRatchetEnvelopeLocked(st ratchetEncapState, peerStagePKs [][]byte) ([]byte, error) {
	ss1, ct1, err := s.suite.stages[0].Encapsulate(peerStagePKs[0])
	if err != nil {
		return nil, err
	}
	defer pqc.ClearBytes(ss1)
	k1, n1 := advanceRatchetStage(st.ck, 1, ct1, ss1, st.nonceLen)
	defer pqc.ClearBytes(k1[:])
	defer pqc.ClearBytes(n1)

	if len(s.suite.stages) == 1 {
		return aeadCtx{id: s.suite.aead, key: st.k0, nonce: st.n0}.seal(nil, ct1, st.re0PK)
	}
	ss2, ct2, err := s.suite.stages[1].Encapsulate(peerStagePKs[1])
	if err != nil {
		return nil, err
	}
	defer pqc.ClearBytes(ss2)
	k2, n2 := advanceRatchetStage(st.ck, 2, ct2, ss2, st.nonceLen)
	pqc.ClearBytes(k2[:])
	pqc.ClearBytes(n2)

	env1, err := aeadCtx{id: s.suite.aead, key: &k1, nonce: n1}.seal(nil, ct2, ct1)
	if err != nil {
		return nil, err
	}
	inner0 := append(append([]byte(nil), ct1...), env1...)
	defer pqc.ClearBytes(inner0)
	return aeadCtx{id: s.suite.aead, key: st.k0, nonce: st.n0}.seal(nil, inner0, st.re0PK)
}

// +checklocks:s.mu
func (s *Session) commitRatchetLocked(ck *[32]byte, rid uint32, kemOK, aeadOK bool) error {
	oldRatchetEpoch := s.core.RatchetEpoch
	res := stepKEMRatchetCommitCore(s.core, rid, kemOK, aeadOK)
	s.core = res.Next
	if !res.Accepted {
		return s.failStepLocked(res, nil)
	}
	nextI2R, nextR2I := splitRatchetKeys(ck, oldRatchetEpoch, rid)
	if res.ZeroizeSecrets {
		pqc.ClearBytes(s.i2r[:])
		pqc.ClearBytes(s.r2i[:])
	}
	s.i2r, s.r2i = nextI2R, nextR2I
	pqc.ClearBytes(nextI2R[:])
	pqc.ClearBytes(nextR2I[:])
	s.pending.clear(s.suite.stages)
	s.replay.reset()
	return nil
}

// +checklocks:s.mu
func (s *Session) respondKEMRatchetBodyLocked(rid uint32, body, aad []byte) ([]byte, error) {
	nonceLen, err := aeadNonceSize(s.suite.aead)
	if err != nil {
		return nil, err
	}
	peerPK0, peerStagePKs := splitPeerRatchetPKs(s.suite, body)
	re0, err := generateClassicalEph(s.suite.classical)
	if err != nil {
		return nil, err
	}
	defer re0.destroy()
	ss0, err := re0.dh(s.suite.classical, peerPK0)
	if err != nil {
		return nil, s.commitRatchetLocked(nil, rid, false, true)
	}
	defer pqc.ClearBytes(ss0)

	ck, k0, n0 := initRatchetState(&s.i2r, &s.r2i, s.core.RatchetEpoch, rid, body, re0.pk, ss0, nonceLen)
	defer func() { pqc.ClearBytes(ck[:]); pqc.ClearBytes(k0[:]); pqc.ClearBytes(n0) }()

	env0, err := s.sealRatchetEnvelopeLocked(ratchetEncapState{ck: &ck, k0: &k0, n0: n0, re0PK: re0.pk, nonceLen: nonceLen}, peerStagePKs)
	if err != nil {
		return nil, s.commitRatchetLocked(nil, rid, false, false)
	}
	respBody := append(append([]byte(nil), re0.pk...), env0...)
	defer pqc.ClearBytes(respBody)
	respFrame, err := s.appendSealFrameLocked(nil, frameSpec{frameType: FrameKEMRatchetResp, ratchetID: rid}, respBody, aad)
	if err != nil {
		return nil, err
	}
	s.clearPendingLocked()
	if err := s.commitRatchetLocked(&ck, rid, true, true); err != nil {
		return nil, err
	}
	return respFrame, nil
}

// RespondKEMRatchet authenticates a FrameKEMRatchetInit, performs a cascaded KEM ratchet encapsulation,
// emits FrameKEMRatchetResp, and advances both directional keys to the next epoch.
func (s *Session) RespondKEMRatchet(initFrame, aad []byte) ([]byte, error) {
	if s == nil {
		return nil, pqc.ErrInvalidKey
	}
	s.mu.Lock()
	defer s.mu.Unlock()
	if err := s.checkRatchetReadyLocked(); err != nil {
		return nil, err
	}
	_, rid, body, err := s.appendOpenFrameLocked(nil, initFrame, aad, frameExpect{
		exactType: FrameKEMRatchetInit, exactPTLen: s.suite.publicKeyRawSize(),
	})
	if err != nil {
		return nil, err
	}
	defer pqc.ClearBytes(body)
	return s.respondKEMRatchetBodyLocked(rid, body, aad)
}

// +checklocks:s.mu
func (s *Session) decapRatchetStageLocked(ck *[32]byte, stageIdx int, ct []byte, nonceLen int) ([32]byte, []byte, error) {
	ss, err := s.suite.stages[stageIdx].Decapsulate(s.pending.ephPQ[stageIdx], ct)
	if err != nil {
		return [32]byte{}, nil, pqc.ErrOpenFailed
	}
	defer pqc.ClearBytes(ss)
	k, n := advanceRatchetStage(ck, uint8(stageIdx+1), ct, ss, nonceLen) //nolint:gosec // stageIdx is 0 or 1
	return k, n, nil
}

// +checklocks:s.mu
func (s *Session) openRatchetStagesLocked(ck *[32]byte, inner0 []byte, nonceLen, tagSz int) error {
	ct1Len := s.suite.stages[0].CiphertextSize
	if len(s.suite.stages) == 1 {
		if len(inner0) != ct1Len {
			return pqc.ErrOpenFailed
		}
		k1, n1, err := s.decapRatchetStageLocked(ck, 0, inner0, nonceLen)
		pqc.ClearBytes(k1[:])
		pqc.ClearBytes(n1)
		return err
	}
	ct2Len := s.suite.stages[1].CiphertextSize
	if len(inner0) != ct1Len+ct2Len+tagSz {
		return pqc.ErrOpenFailed
	}
	ct1, env1 := inner0[:ct1Len], inner0[ct1Len:]
	k1, n1, err := s.decapRatchetStageLocked(ck, 0, ct1, nonceLen)
	if err != nil {
		return err
	}
	defer pqc.ClearBytes(k1[:])
	defer pqc.ClearBytes(n1)

	ct2, err := aeadCtx{id: s.suite.aead, key: &k1, nonce: n1}.open(nil, env1, ct1)
	if err != nil || len(ct2) != ct2Len {
		pqc.ClearBytes(ct2)
		return pqc.ErrOpenFailed
	}
	defer pqc.ClearBytes(ct2)
	k2, n2, err := s.decapRatchetStageLocked(ck, 1, ct2, nonceLen)
	pqc.ClearBytes(k2[:])
	pqc.ClearBytes(n2)
	return err
}

// +checklocks:s.mu
func (s *Session) finalizeKEMRatchetBodyLocked(rid uint32, body []byte, nonceLen, tagSz int) error {
	pk0Len := s.suite.classical.PublicKeySize()
	re0, env0 := body[:pk0Len], body[pk0Len:]
	ss0, err := s.pending.eph0.dh(s.suite.classical, re0)
	if err != nil {
		return s.commitRatchetLocked(nil, rid, false, true)
	}
	defer pqc.ClearBytes(ss0)

	ck, k0, n0 := initRatchetState(&s.i2r, &s.r2i, s.core.RatchetEpoch, rid, s.pending.initBody, re0, ss0, nonceLen)
	defer func() { pqc.ClearBytes(ck[:]); pqc.ClearBytes(k0[:]); pqc.ClearBytes(n0) }()

	inner0, err := aeadCtx{id: s.suite.aead, key: &k0, nonce: n0}.open(nil, env0, re0)
	if err != nil {
		return s.commitRatchetLocked(nil, rid, true, false)
	}
	defer pqc.ClearBytes(inner0)

	if err := s.openRatchetStagesLocked(&ck, inner0, nonceLen, tagSz); err != nil {
		return s.commitRatchetLocked(nil, rid, false, false)
	}
	return s.commitRatchetLocked(&ck, rid, true, true)
}

// FinalizeKEMRatchet opens a FrameKEMRatchetResp against the pending ratchet keys and advances
// both directional transport keys to the next epoch.
func (s *Session) FinalizeKEMRatchet(respFrame, aad []byte) error {
	if s == nil {
		return pqc.ErrInvalidKey
	}
	s.mu.Lock()
	defer s.mu.Unlock()
	if err := s.checkRatchetReadyLocked(); err != nil {
		return err
	}
	if !s.pending.active || !s.core.RatchetPending {
		return pqc.ErrOpenFailed
	}
	nonceLen, tagSz, _, err := aeadSizes(s.suite.aead)
	if err != nil {
		return pqc.ErrOpenFailed
	}
	pk0Len := s.suite.classical.PublicKeySize()
	_, rid, body, err := s.appendOpenFrameLocked(nil, respFrame, aad, frameExpect{
		exactType: FrameKEMRatchetResp, checkRatchetID: true, wantRatchetID: s.pending.ratchetID,
		exactPTLen: -1, minPTLen: pk0Len + s.suite.stages[0].CiphertextSize + tagSz,
	})
	if err != nil {
		return err
	}
	defer pqc.ClearBytes(body)
	return s.finalizeKEMRatchetBodyLocked(rid, body, nonceLen, tagSz)
}
