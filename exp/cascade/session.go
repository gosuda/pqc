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
	eph0      classicalEph
	ephPQ     []any
}

func (pr *pendingRatchet) clear(stages []StageKEM) {
	pr.eph0.destroy()
	for i, sk := range pr.ephPQ {
		if sk != nil && i < len(stages) {
			stages[i].DestroyKey(sk)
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

func encodeGPCTHeader(suiteID pqc.SuiteID, frameType uint8, epoch uint32, seq uint64, ratchetID, ctLen uint32) [TransportHeaderSize]byte {
	var h [TransportHeaderSize]byte
	h[0], h[1], h[2], h[3] = 'G', 'P', 'C', 'T'
	h[4] = WireVersion
	binary.BigEndian.PutUint16(h[5:7], uint16(suiteID))
	h[7] = frameType
	binary.BigEndian.PutUint32(h[8:12], epoch)
	binary.BigEndian.PutUint64(h[12:20], seq)
	// h[20:22] flags = 0
	binary.BigEndian.PutUint32(h[22:26], ratchetID)
	binary.BigEndian.PutUint32(h[26:30], ctLen)
	return h
}

func buildFrameAAD(hdr30 *[TransportHeaderSize]byte, userAAD []byte) []byte {
	out := make([]byte, 0, TransportHeaderSize+8+len(userAAD))
	out = append(out, hdr30[:]...)
	var lp [8]byte
	binary.BigEndian.PutUint64(lp[:], uint64(len(userAAD)))
	out = append(out, lp[:]...)
	return append(out, userAAD...)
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
	return s.appendSealFrameLocked(dst, FrameData, 0, plaintext, aad)
}

// +checklocks:s.mu
func (s *Session) appendSealFrameLocked(dst []byte, frameType uint8, ratchetID uint32, plaintext, aad []byte) ([]byte, error) {
	if err := s.checkAliveLocked(); err != nil {
		return nil, err
	}
	if s.sendSeq == math.MaxUint64 {
		return nil, pqc.ErrMessageTooLarge
	}
	tagSz, err := aeadTagSize(s.suite.aead)
	if err != nil {
		return nil, err
	}
	nonceLen, err := aeadNonceSize(s.suite.aead)
	if err != nil {
		return nil, err
	}
	overhead := TransportHeaderSize + tagSz
	if len(plaintext) > math.MaxInt-overhead || uint64(len(plaintext)+tagSz) > math.MaxUint32 {
		return nil, pqc.ErrMessageTooLarge
	}
	needed := overhead + len(plaintext)
	if outRegion, willReuse := slicealias.ProspectiveAppend(dst, needed); willReuse {
		if slicealias.AnyOverlap(outRegion, plaintext) || slicealias.AnyOverlap(outRegion, aad) {
			return nil, pqc.ErrInvalidInput
		}
	}

	origLen := len(dst)
	ctLen := uint32(len(plaintext) + tagSz) //nolint:gosec // bounded above by MaxUint32
	hdr := encodeGPCTHeader(s.suite.id, frameType, s.sendEpoch, s.sendSeq, ratchetID, ctLen)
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
	sealed, err := aeadSeal(s.suite.aead, key, nonce, dst, plaintext, frameAAD)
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

// AppendOpen verifies and decrypts a GPCT FrameData (or FrameSymRekey) packet, appending plaintext to dst.
func (s *Session) AppendOpen(dst, frame, aad []byte) ([]byte, error) {
	if s == nil {
		return nil, pqc.ErrInvalidKey
	}
	s.mu.Lock()
	defer s.mu.Unlock()
	ft, _, out, err := s.appendOpenFrameLocked(dst, frame, aad, true)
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
func (s *Session) appendOpenFrameLocked(dst, frame, aad []byte, allowDataOrRekey bool) (frameType uint8, ratchetID uint32, out []byte, err error) {
	if err := s.checkAliveLocked(); err != nil {
		return 0, 0, nil, err
	}
	if len(frame) < TransportHeaderSize {
		return 0, 0, nil, pqc.ErrOpenFailed
	}
	if frame[0] != 'G' || frame[1] != 'P' || frame[2] != 'C' || frame[3] != 'T' {
		return 0, 0, nil, pqc.ErrOpenFailed
	}
	if frame[4] != WireVersion {
		return 0, 0, nil, pqc.ErrUnsupportedSuite
	}
	gotSuite := pqc.SuiteID(binary.BigEndian.Uint16(frame[5:7]))
	if gotSuite != s.suite.id {
		return 0, 0, nil, pqc.ErrSuiteMismatch
	}
	frameType = frame[7]
	epoch := binary.BigEndian.Uint32(frame[8:12])
	seq := binary.BigEndian.Uint64(frame[12:20])
	flags := binary.BigEndian.Uint16(frame[20:22])
	ratchetID = binary.BigEndian.Uint32(frame[22:26])
	ctLen := binary.BigEndian.Uint32(frame[26:30])

	if flags != 0 || epoch != s.recvEpoch {
		return 0, 0, nil, pqc.ErrOpenFailed
	}
	tagSz, err := aeadTagSize(s.suite.aead)
	if err != nil || int(ctLen) < tagSz || len(frame) != TransportHeaderSize+int(ctLen) {
		return 0, 0, nil, pqc.ErrOpenFailed
	}
	if allowDataOrRekey && frameType != FrameData && frameType != FrameSymRekey {
		return 0, 0, nil, pqc.ErrOpenFailed
	}
	if !s.replay.check(seq) {
		return 0, 0, nil, pqc.ErrOpenFailed
	}

	ptLen := int(ctLen) - tagSz
	if outRegion, willReuse := slicealias.ProspectiveAppend(dst, ptLen); willReuse {
		if slicealias.AnyOverlap(outRegion, frame) || slicealias.AnyOverlap(outRegion, aad) {
			return 0, 0, nil, pqc.ErrInvalidInput
		}
	}

	var hdr [TransportHeaderSize]byte
	copy(hdr[:], frame[:TransportHeaderSize])
	frameAAD := buildFrameAAD(&hdr, aad)

	nonceLen, err := aeadNonceSize(s.suite.aead)
	if err != nil {
		return 0, 0, nil, pqc.ErrOpenFailed
	}
	dir, key := s.recvDirAndKeyLocked()
	nonce := deriveFrameNonce(dir, key, epoch, seq, nonceLen)
	defer pqc.ClearBytes(nonce)

	origLen := len(dst)
	out, err = aeadOpen(s.suite.aead, key, nonce, dst, frame[TransportHeaderSize:], frameAAD)
	if err != nil {
		if cap(dst) >= origLen+ptLen {
			pqc.ClearBytes(dst[origLen : origLen+ptLen])
		}
		return 0, 0, nil, pqc.ErrOpenFailed
	}
	s.replay.mark(seq)
	return frameType, ratchetID, out, nil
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
	frame, err := s.appendSealFrameLocked(nil, FrameSymRekey, 0, nil, aad)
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

// InitiateKEMRatchet generates fresh ephemeral stage keypairs and emits a FrameKEMRatchetInit frame.
func (s *Session) InitiateKEMRatchet(aad []byte) ([]byte, error) {
	if s == nil {
		return nil, pqc.ErrInvalidKey
	}
	s.mu.Lock()
	defer s.mu.Unlock()
	if err := s.checkAliveLocked(); err != nil {
		return nil, err
	}
	if s.sendEpoch == math.MaxUint32 || s.recvEpoch == math.MaxUint32 {
		return nil, pqc.ErrMessageTooLarge
	}

	s.pending.clear(s.suite.stages)
	eph0, err := generateClassicalEph(s.suite.classical)
	if err != nil {
		return nil, err
	}
	ephPQ := make([]any, len(s.suite.stages))
	body := make([]byte, 0, s.suite.publicKeyRawSize())
	body = append(body, eph0.pk...)
	for i, st := range s.suite.stages {
		pk, sk, err := st.GenerateKey()
		if err != nil {
			eph0.destroy()
			for j := range i {
				s.suite.stages[j].DestroyKey(ephPQ[j])
			}
			return nil, err
		}
		ephPQ[i] = sk
		body = append(body, pk...)
	}

	rid := s.nextRatchetID
	s.nextRatchetID++
	frame, err := s.appendSealFrameLocked(nil, FrameKEMRatchetInit, rid, body, aad)
	if err != nil {
		eph0.destroy()
		for i, sk := range ephPQ {
			s.suite.stages[i].DestroyKey(sk)
		}
		return nil, err
	}
	s.pending = pendingRatchet{
		active:    true,
		ratchetID: rid,
		eph0:      eph0,
		ephPQ:     ephPQ,
	}
	return frame, nil
}

// RespondKEMRatchet authenticates a FrameKEMRatchetInit, performs a cascaded KEM ratchet encapsulation,
// emits FrameKEMRatchetResp, and advances both directional keys to epoch+1.
func (s *Session) RespondKEMRatchet(initFrame, aad []byte) ([]byte, error) {
	if s == nil {
		return nil, pqc.ErrInvalidKey
	}
	s.mu.Lock()
	defer s.mu.Unlock()
	ft, rid, body, err := s.appendOpenFrameLocked(nil, initFrame, aad, false)
	if err != nil {
		return nil, err
	}
	if ft != FrameKEMRatchetInit || len(body) != s.suite.publicKeyRawSize() {
		return nil, pqc.ErrOpenFailed
	}
	if s.sendEpoch == math.MaxUint32 || s.recvEpoch == math.MaxUint32 {
		return nil, pqc.ErrMessageTooLarge
	}
	nonceLen, err := aeadNonceSize(s.suite.aead)
	if err != nil {
		return nil, err
	}

	pk0Len := s.suite.classical.PublicKeySize()
	peerPK0 := body[:pk0Len]
	peerStagePKs := make([][]byte, len(s.suite.stages))
	off := pk0Len
	for i, st := range s.suite.stages {
		peerStagePKs[i] = body[off : off+st.PublicKeySize]
		off += st.PublicKeySize
	}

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

	ck, k0, n0 := initRatchetState(&s.i2r, &s.r2i, s.recvEpoch, rid, re0.pk, ss0, nonceLen)
	defer pqc.ClearBytes(ck[:])
	defer pqc.ClearBytes(k0[:])
	defer pqc.ClearBytes(n0)

	ss1, ct1, err := s.suite.stages[0].Encapsulate(peerStagePKs[0])
	if err != nil {
		return nil, err
	}
	defer pqc.ClearBytes(ss1)
	k1, n1 := advanceRatchetStage(&ck, 1, ct1, ss1, nonceLen)
	defer pqc.ClearBytes(k1[:])
	defer pqc.ClearBytes(n1)

	var env0 []byte
	if len(s.suite.stages) == 1 {
		env0, err = aeadSeal(s.suite.aead, &k0, n0, nil, ct1, re0.pk)
		if err != nil {
			return nil, err
		}
	} else {
		ss2, ct2, err := s.suite.stages[1].Encapsulate(peerStagePKs[1])
		if err != nil {
			return nil, err
		}
		defer pqc.ClearBytes(ss2)
		k2, n2 := advanceRatchetStage(&ck, 2, ct2, ss2, nonceLen)
		pqc.ClearBytes(k2[:])
		pqc.ClearBytes(n2)

		env1, err := aeadSeal(s.suite.aead, &k1, n1, nil, ct2, ct1)
		if err != nil {
			return nil, err
		}
		inner0 := append(append([]byte(nil), ct1...), env1...)
		env0, err = aeadSeal(s.suite.aead, &k0, n0, nil, inner0, re0.pk)
		pqc.ClearBytes(inner0)
		if err != nil {
			return nil, err
		}
	}

	respBody := append(append([]byte(nil), re0.pk...), env0...)
	respFrame, err := s.appendSealFrameLocked(nil, FrameKEMRatchetResp, rid, respBody, aad)
	if err != nil {
		return nil, err
	}

	nextI2R, nextR2I := splitRatchetKeys(&ck, s.recvEpoch, rid)
	pqc.ClearBytes(s.i2r[:])
	pqc.ClearBytes(s.r2i[:])
	s.i2r = nextI2R
	s.r2i = nextR2I
	pqc.ClearBytes(nextI2R[:])
	pqc.ClearBytes(nextR2I[:])
	s.sendEpoch++
	s.sendSeq = 0
	s.recvEpoch++
	s.replay.reset()
	return respFrame, nil
}

// FinalizeKEMRatchet opens a FrameKEMRatchetResp against the pending ratchet keys and advances
// both directional transport keys to epoch+1.
func (s *Session) FinalizeKEMRatchet(respFrame, aad []byte) error {
	if s == nil {
		return pqc.ErrInvalidKey
	}
	s.mu.Lock()
	defer s.mu.Unlock()
	if !s.pending.active {
		return pqc.ErrOpenFailed
	}
	ft, rid, body, err := s.appendOpenFrameLocked(nil, respFrame, aad, false)
	if err != nil {
		return err
	}
	if ft != FrameKEMRatchetResp || rid != s.pending.ratchetID {
		return pqc.ErrOpenFailed
	}
	nonceLen, err := aeadNonceSize(s.suite.aead)
	if err != nil {
		return pqc.ErrOpenFailed
	}
	tagSz, err := aeadTagSize(s.suite.aead)
	if err != nil {
		return pqc.ErrOpenFailed
	}
	pk0Len := s.suite.classical.PublicKeySize()
	if len(body) < pk0Len+s.suite.stages[0].CiphertextSize+tagSz {
		return pqc.ErrOpenFailed
	}

	re0 := body[:pk0Len]
	env0 := body[pk0Len:]
	ss0, err := s.pending.eph0.dh(s.suite.classical, re0)
	if err != nil {
		return pqc.ErrOpenFailed
	}
	defer pqc.ClearBytes(ss0)

	ck, k0, n0 := initRatchetState(&s.i2r, &s.r2i, s.recvEpoch, rid, re0, ss0, nonceLen)
	defer pqc.ClearBytes(ck[:])
	defer pqc.ClearBytes(k0[:])
	defer pqc.ClearBytes(n0)

	inner0, err := aeadOpen(s.suite.aead, &k0, n0, nil, env0, re0)
	if err != nil {
		return pqc.ErrOpenFailed
	}
	defer pqc.ClearBytes(inner0)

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
		k1, n1 := advanceRatchetStage(&ck, 1, inner0, ss1, nonceLen)
		pqc.ClearBytes(k1[:])
		pqc.ClearBytes(n1)
	} else {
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
		k1, n1 := advanceRatchetStage(&ck, 1, ct1, ss1, nonceLen)
		defer pqc.ClearBytes(k1[:])
		defer pqc.ClearBytes(n1)

		ct2, err := aeadOpen(s.suite.aead, &k1, n1, nil, env1, ct1)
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
		k2, n2 := advanceRatchetStage(&ck, 2, ct2, ss2, nonceLen)
		pqc.ClearBytes(k2[:])
		pqc.ClearBytes(n2)
	}

	nextI2R, nextR2I := splitRatchetKeys(&ck, s.recvEpoch, rid)
	pqc.ClearBytes(s.i2r[:])
	pqc.ClearBytes(s.r2i[:])
	s.i2r = nextI2R
	s.r2i = nextR2I
	pqc.ClearBytes(nextI2R[:])
	pqc.ClearBytes(nextR2I[:])
	s.pending.clear(s.suite.stages)
	s.sendEpoch++
	s.sendSeq = 0
	s.recvEpoch++
	s.replay.reset()
	return nil
}
