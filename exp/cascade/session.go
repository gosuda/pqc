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
	pr.ephPQ = nil
	pr.active = false
	pr.ratchetID = 0
}

// Session carries directional CascadePQS transport keys, 128-packet anti-replay state,
// unilateral symmetric rekeying, and cascaded KEM ratcheting.
type Session struct {
	mu sync.Mutex
	// +checklocks:mu
	initialized bool
	// +checklocks:mu
	destroyed bool
	// +checklocks:mu
	suite Suite
	// +checklocks:mu
	initiator bool
	// +checklocks:mu
	i2r [32]byte
	// +checklocks:mu
	r2i [32]byte
	// +checklocks:mu
	sendEpoch uint32
	// +checklocks:mu
	sendSeq uint64
	// +checklocks:mu
	recvEpoch uint32
	// +checklocks:mu
	ratchetEpoch uint32
	// +checklocks:mu
	replay replayWindow
	// +checklocks:mu
	nextRatchetID uint32
	// +checklocks:mu
	pending pendingRatchet
}

func newSession(s Suite, initiator bool, i2r, r2i [32]byte) *Session {
	return &Session{
		initialized:   true,
		suite:         s.clone(),
		initiator:     initiator,
		i2r:           i2r,
		r2i:           r2i,
		replay:        newReplayWindow(DefaultReplayWindow),
		nextRatchetID: 1,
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
	return s.sendEpoch
}

// RecvEpoch returns the current inbound epoch.
func (s *Session) RecvEpoch() uint32 {
	if s == nil {
		return 0
	}
	s.mu.Lock()
	defer s.mu.Unlock()
	return s.recvEpoch
}

// RatchetEpoch returns the bilateral KEM ratchet epoch (independent of unilateral SymRekey epochs).
func (s *Session) RatchetEpoch() uint32 {
	if s == nil {
		return 0
	}
	s.mu.Lock()
	defer s.mu.Unlock()
	return s.ratchetEpoch
}

// Destroy wipes all directional transport keys and pending ratchet keys.
func (s *Session) Destroy() {
	if s == nil {
		return
	}
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.destroyed {
		return
	}
	pqc.ClearBytes(s.i2r[:])
	pqc.ClearBytes(s.r2i[:])
	s.pending.clear(s.suite.stages)
	s.destroyed = true
}

// +checklocks:s.mu
func (s *Session) checkAliveLocked() error {
	if !s.initialized || !s.suite.valid() {
		return pqc.ErrInvalidKey
	}
	if s.destroyed {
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
	suiteID   pqc.SuiteID
	frameType uint8
	epoch     uint32
	seq       uint64
	ratchetID uint32
	ctLen     uint32
}

func (h gpctHeader) encode() [TransportHeaderSize]byte {
	var out [TransportHeaderSize]byte
	out[0], out[1], out[2], out[3] = 'G', 'P', 'C', 'T'
	out[4] = WireVersion
	binary.BigEndian.PutUint16(out[5:7], uint16(h.suiteID))
	out[7] = h.frameType
	binary.BigEndian.PutUint32(out[8:12], h.epoch)
	binary.BigEndian.PutUint64(out[12:20], h.seq)
	// out[20:22] flags = 0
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
		suiteID:   gotSuite,
		frameType: frame[7],
		epoch:     binary.BigEndian.Uint32(frame[8:12]),
		seq:       binary.BigEndian.Uint64(frame[12:20]),
		ratchetID: binary.BigEndian.Uint32(frame[22:26]),
		ctLen:     binary.BigEndian.Uint32(frame[26:30]),
	}, nil
}

func buildFrameAAD(hdr30 *[TransportHeaderSize]byte, userAAD []byte) []byte {
	out := make([]byte, 0, TransportHeaderSize+8+len(userAAD))
	out = append(out, hdr30[:]...)
	var lp [8]byte
	binary.BigEndian.PutUint64(lp[:], uint64(len(userAAD)))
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
func (s *Session) appendSealFrameLocked(dst []byte, spec frameSpec, plaintext, aad []byte) ([]byte, error) {
	if err := s.checkAliveLocked(); err != nil {
		return nil, err
	}
	if s.sendSeq == math.MaxUint64 {
		return nil, pqc.ErrMessageTooLarge
	}
	nonceLen, tagSz, maxPT, err := aeadSizes(s.suite.aead)
	if err != nil {
		return nil, err
	}
	if uint64(len(plaintext)) > maxPT {
		return nil, pqc.ErrMessageTooLarge
	}
	needed, err := checkSealBounds(dst, plaintext, aad, TransportHeaderSize+tagSz)
	if err != nil {
		return nil, err
	}

	origLen := len(dst)
	hdr := gpctHeader{
		suiteID:   s.suite.id,
		frameType: spec.frameType,
		epoch:     s.sendEpoch,
		seq:       s.sendSeq,
		ratchetID: spec.ratchetID,
		ctLen:     uint32(len(plaintext) + tagSz), //nolint:gosec // bounded above by maxPT
	}.encode()
	frameAAD := buildFrameAAD(&hdr, aad)

	dir, key := s.sendDirAndKeyLocked()
	nonce := deriveFrameNonce(dir, key, s.sendEpoch, s.sendSeq, nonceLen)
	defer pqc.ClearBytes(nonce)

	if cap(dst)-origLen < needed {
		grown := make([]byte, origLen, origLen+needed)
		copy(grown, dst)
		dst = grown
	}
	dst = append(dst, hdr[:]...)
	sealed, err := aeadCtx{id: s.suite.aead, key: key, nonce: nonce}.seal(dst, plaintext, frameAAD)
	if err != nil {
		pqc.ClearBytes(dst[origLen:])
		return nil, err
	}
	s.sendSeq++
	return sealed, nil
}

// Open verifies and decrypts a GPCT FrameData (or FrameSymRekey) packet.
func (s *Session) Open(frame, aad []byte) ([]byte, error) {
	return s.AppendOpen(nil, frame, aad)
}

type frameExpect struct {
	allowDataOrRekey bool
	exactType        uint8
	checkRatchetID   bool
	wantRatchetID    uint32
	exactPTLen       int // >= 0 enforces exact plaintext length
	minPTLen         int // > 0 enforces minimum plaintext length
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

// AppendOpen verifies and decrypts a GPCT FrameData (or FrameSymRekey) packet, appending plaintext to dst.
func (s *Session) AppendOpen(dst, frame, aad []byte) ([]byte, error) {
	if s == nil {
		return nil, pqc.ErrInvalidKey
	}
	s.mu.Lock()
	defer s.mu.Unlock()
	ft, _, out, err := s.appendOpenFrameLocked(dst, frame, aad, frameExpect{
		allowDataOrRekey: true,
		exactPTLen:       -1,
	})
	if err != nil {
		return nil, err
	}
	if ft == FrameSymRekey {
		dir, key := s.recvDirAndKeyLocked()
		next := deriveSymRekey(dir, key, s.recvEpoch)
		pqc.ClearBytes(key[:])
		*key = next
		pqc.ClearBytes(next[:])
		s.recvEpoch++
		s.replay.reset()
		return out, nil
	}
	return out, nil
}

// +checklocks:s.mu
func (s *Session) validateOpenHeaderLocked(frame []byte, exp frameExpect) (gpctHeader, int, int, error) {
	hdr, err := parseGPCTHeader(frame, s.suite.id)
	if err != nil {
		return gpctHeader{}, 0, 0, err
	}
	nonceLen, tagSz, _, err := aeadSizes(s.suite.aead)
	if err != nil || hdr.epoch != s.recvEpoch {
		return gpctHeader{}, 0, 0, pqc.ErrOpenFailed
	}
	if int(hdr.ctLen) < tagSz || len(frame) != TransportHeaderSize+int(hdr.ctLen) {
		return gpctHeader{}, 0, 0, pqc.ErrOpenFailed
	}
	ptLen := int(hdr.ctLen) - tagSz
	if err := validateFrameExpect(hdr, ptLen, exp); err != nil {
		return gpctHeader{}, 0, 0, err
	}
	if !s.replay.check(hdr.seq) {
		return gpctHeader{}, 0, 0, pqc.ErrOpenFailed
	}
	return hdr, nonceLen, ptLen, nil
}

// +checklocks:s.mu
func (s *Session) appendOpenFrameLocked(dst, frame, aad []byte, exp frameExpect) (frameType uint8, ratchetID uint32, out []byte, err error) {
	if err := s.checkAliveLocked(); err != nil {
		return 0, 0, nil, err
	}
	hdr, nonceLen, ptLen, err := s.validateOpenHeaderLocked(frame, exp)
	if err != nil {
		return 0, 0, nil, err
	}
	if err := checkOpenAlias(dst, frame, aad, ptLen); err != nil {
		return 0, 0, nil, err
	}

	var hdrBytes [TransportHeaderSize]byte
	copy(hdrBytes[:], frame[:TransportHeaderSize])
	frameAAD := buildFrameAAD(&hdrBytes, aad)

	dir, key := s.recvDirAndKeyLocked()
	nonce := deriveFrameNonce(dir, key, hdr.epoch, hdr.seq, nonceLen)
	defer pqc.ClearBytes(nonce)

	origLen := len(dst)
	out, err = aeadCtx{id: s.suite.aead, key: key, nonce: nonce}.open(dst, frame[TransportHeaderSize:], frameAAD)
	if err != nil {
		if cap(dst)-origLen >= ptLen {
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
	if s.sendEpoch == math.MaxUint32 {
		return nil, pqc.ErrMessageTooLarge
	}
	frame, err := s.appendSealFrameLocked(nil, frameSpec{frameType: FrameSymRekey}, nil, aad)
	if err != nil {
		return nil, err
	}
	dir, key := s.sendDirAndKeyLocked()
	next := deriveSymRekey(dir, key, s.sendEpoch)
	pqc.ClearBytes(key[:])
	*key = next
	pqc.ClearBytes(next[:])
	s.sendEpoch++
	s.sendSeq = 0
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
	if s.sendEpoch == math.MaxUint32 || s.recvEpoch == math.MaxUint32 || s.ratchetEpoch == math.MaxUint32 {
		return pqc.ErrMessageTooLarge
	}
	return nil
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

	s.pending.clear(s.suite.stages)
	eph0, ephPQ, body, err := generateRatchetEphemerals(s.suite)
	if err != nil {
		return nil, err
	}

	rid := s.nextRatchetID
	s.nextRatchetID++
	frame, err := s.appendSealFrameLocked(nil, frameSpec{frameType: FrameKEMRatchetInit, ratchetID: rid}, body, aad)
	if err != nil {
		pending := pendingRatchet{initBody: body, eph0: eph0, ephPQ: ephPQ}
		pending.clear(s.suite.stages)
		return nil, err
	}
	s.pending = pendingRatchet{
		active:    true,
		ratchetID: rid,
		initBody:  body,
		eph0:      eph0,
		ephPQ:     ephPQ,
	}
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
	ck       *[32]byte
	k0       *[32]byte
	n0       []byte
	re0PK    []byte
	nonceLen int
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
func (s *Session) commitRatchetLocked(ck *[32]byte, rid uint32) {
	nextI2R, nextR2I := splitRatchetKeys(ck, s.ratchetEpoch, rid)
	pqc.ClearBytes(s.i2r[:])
	pqc.ClearBytes(s.r2i[:])
	s.i2r = nextI2R
	s.r2i = nextR2I
	pqc.ClearBytes(nextI2R[:])
	pqc.ClearBytes(nextR2I[:])
	s.pending.clear(s.suite.stages)
	s.ratchetEpoch++
	s.sendEpoch++
	s.sendSeq = 0
	s.recvEpoch++
	s.replay.reset()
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
		exactType:  FrameKEMRatchetInit,
		exactPTLen: s.suite.publicKeyRawSize(),
	})
	if err != nil {
		return nil, err
	}
	defer pqc.ClearBytes(body)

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
		return nil, pqc.ErrOpenFailed
	}
	defer pqc.ClearBytes(ss0)

	ck, k0, n0 := initRatchetState(&s.i2r, &s.r2i, s.ratchetEpoch, rid, body, re0.pk, ss0, nonceLen)
	defer pqc.ClearBytes(ck[:])
	defer pqc.ClearBytes(k0[:])
	defer pqc.ClearBytes(n0)

	env0, err := s.sealRatchetEnvelopeLocked(ratchetEncapState{
		ck: &ck, k0: &k0, n0: n0, re0PK: re0.pk, nonceLen: nonceLen,
	}, peerStagePKs)
	if err != nil {
		return nil, err
	}

	respBody := append(append([]byte(nil), re0.pk...), env0...)
	defer pqc.ClearBytes(respBody)
	respFrame, err := s.appendSealFrameLocked(nil, frameSpec{frameType: FrameKEMRatchetResp, ratchetID: rid}, respBody, aad)
	if err != nil {
		return nil, err
	}
	s.commitRatchetLocked(&ck, rid)
	return respFrame, nil
}

// +checklocks:s.mu
func (s *Session) openRatchetStagesLocked(ck *[32]byte, inner0 []byte, nonceLen, tagSz int) error {
	ct1Len := s.suite.stages[0].CiphertextSize
	if len(s.suite.stages) == 1 {
		if len(inner0) != ct1Len {
			return pqc.ErrOpenFailed
		}
		ss1, err := s.suite.stages[0].Decapsulate(s.pending.ephPQ[0], inner0)
		if err != nil {
			return pqc.ErrOpenFailed
		}
		defer pqc.ClearBytes(ss1)
		k1, n1 := advanceRatchetStage(ck, 1, inner0, ss1, nonceLen)
		pqc.ClearBytes(k1[:])
		pqc.ClearBytes(n1)
		return nil
	}
	return s.openRatchetStage2Locked(ck, inner0, nonceLen, tagSz)
}

// +checklocks:s.mu
func (s *Session) openRatchetStage2Locked(ck *[32]byte, inner0 []byte, nonceLen, tagSz int) error {
	ct1Len := s.suite.stages[0].CiphertextSize
	ct2Len := s.suite.stages[1].CiphertextSize
	if len(inner0) != ct1Len+ct2Len+tagSz {
		return pqc.ErrOpenFailed
	}
	ct1 := inner0[:ct1Len]
	env1 := inner0[ct1Len:]
	ss1, err := s.suite.stages[0].Decapsulate(s.pending.ephPQ[0], ct1)
	if err != nil {
		return pqc.ErrOpenFailed
	}
	defer pqc.ClearBytes(ss1)
	k1, n1 := advanceRatchetStage(ck, 1, ct1, ss1, nonceLen)
	defer pqc.ClearBytes(k1[:])
	defer pqc.ClearBytes(n1)

	ct2, err := aeadCtx{id: s.suite.aead, key: &k1, nonce: n1}.open(nil, env1, ct1)
	if err != nil || len(ct2) != ct2Len {
		pqc.ClearBytes(ct2)
		return pqc.ErrOpenFailed
	}
	defer pqc.ClearBytes(ct2)
	ss2, err := s.suite.stages[1].Decapsulate(s.pending.ephPQ[1], ct2)
	if err != nil {
		return pqc.ErrOpenFailed
	}
	defer pqc.ClearBytes(ss2)
	k2, n2 := advanceRatchetStage(ck, 2, ct2, ss2, nonceLen)
	pqc.ClearBytes(k2[:])
	pqc.ClearBytes(n2)
	return nil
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
	if !s.pending.active {
		return pqc.ErrOpenFailed
	}
	nonceLen, tagSz, _, err := aeadSizes(s.suite.aead)
	if err != nil {
		return pqc.ErrOpenFailed
	}
	pk0Len := s.suite.classical.PublicKeySize()
	_, rid, body, err := s.appendOpenFrameLocked(nil, respFrame, aad, frameExpect{
		exactType:      FrameKEMRatchetResp,
		checkRatchetID: true,
		wantRatchetID:  s.pending.ratchetID,
		exactPTLen:     -1,
		minPTLen:       pk0Len + s.suite.stages[0].CiphertextSize + tagSz,
	})
	if err != nil {
		return err
	}
	defer pqc.ClearBytes(body)

	re0 := body[:pk0Len]
	env0 := body[pk0Len:]
	ss0, err := s.pending.eph0.dh(s.suite.classical, re0)
	if err != nil {
		return pqc.ErrOpenFailed
	}
	defer pqc.ClearBytes(ss0)

	ck, k0, n0 := initRatchetState(&s.i2r, &s.r2i, s.ratchetEpoch, rid, s.pending.initBody, re0, ss0, nonceLen)
	defer pqc.ClearBytes(ck[:])
	defer pqc.ClearBytes(k0[:])
	defer pqc.ClearBytes(n0)

	inner0, err := aeadCtx{id: s.suite.aead, key: &k0, nonce: n0}.open(nil, env0, re0)
	if err != nil {
		return pqc.ErrOpenFailed
	}
	defer pqc.ClearBytes(inner0)

	if err := s.openRatchetStagesLocked(&ck, inner0, nonceLen, tagSz); err != nil {
		return pqc.ErrOpenFailed
	}
	s.commitRatchetLocked(&ck, rid)
	return nil
}
