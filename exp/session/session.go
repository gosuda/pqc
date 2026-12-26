package session

import (
	"crypto/sha3"
	"encoding/binary"
	"math"
	"sync"

	"gosuda.org/pqc"
)

// Session is a concurrency-safe, ratcheting PQNoise transport session.
type Session struct {
	mu sync.Mutex
	// +checklocks:mu
	destroyed bool

	suite     Suite
	initiator bool
	// +checklocks:mu
	ratchetCfg RatchetConfig
	// +checklocks:mu
	channelBinding [symKeySize]byte
	remoteStatic   *StaticPublicKey

	// +checklocks:mu
	sendKey [symKeySize]byte
	// +checklocks:mu
	recvKey [symKeySize]byte
	// +checklocks:mu
	ratchetCK [symKeySize]byte
	// +checklocks:mu
	sendEpoch uint64
	// +checklocks:mu
	recvEpoch uint64
	// +checklocks:mu
	sendCounter uint64
	// +checklocks:mu
	sendBytes uint64
	// +checklocks:mu
	recvWindow replayWindow
	// +checklocks:mu
	pendingRatchetSK kemPrivateKey
	// +checklocks:mu
	pendingNextEpoch uint64
}

const hardControlHeadroom uint64 = 4

// ChannelBinding returns a fresh copy of the 32-byte handshake transcript hash h.
func (s *Session) ChannelBinding() []byte {
	if s == nil || !s.suite.valid() {
		return nil
	}
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.destroyed {
		return nil
	}
	out := make([]byte, symKeySize)
	copy(out, s.channelBinding[:])
	return out
}

// RemoteStaticPublicKey returns the peer's static KEM public key from the handshake.
// At responder Finish(), initiator authentication is implicit until the responder
// successfully authenticates a transport frame from the initiator.
func (s *Session) RemoteStaticPublicKey() *StaticPublicKey {
	if s == nil || !s.suite.valid() {
		return nil
	}
	return s.remoteStatic
}

// Epoch returns the current (sendEpoch, recvEpoch) pair.
func (s *Session) Epoch() (sendEpoch, recvEpoch uint64) {
	if s == nil || !s.suite.valid() {
		return 0, 0
	}
	s.mu.Lock()
	defer s.mu.Unlock()
	return s.sendEpoch, s.recvEpoch
}

// NeedsRatchet reports whether outbound messages or bytes reached the configured ratchet trigger.
func (s *Session) NeedsRatchet() bool {
	if s == nil || !s.suite.valid() {
		return false
	}
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.destroyed {
		return false
	}
	return s.sendCounter >= s.ratchetCfg.MaxMessagesPerEpoch || s.sendBytes >= s.ratchetCfg.MaxBytesPerEpoch
}

// +checklocks:s.mu
func (s *Session) clearStalePendingLocked() {
	if s.pendingRatchetSK != nil && s.pendingNextEpoch <= max(s.sendEpoch, s.recvEpoch) {
		s.pendingRatchetSK.destroy()
		s.pendingRatchetSK = nil
		s.pendingNextEpoch = 0
	}
}

// CancelPendingKEMRatchet wipes any in-flight outbound KEM ratchet state (for example after
// a datagram timeout), allowing subsequent Seal, SymmetricRekey, or StartKEMRatchet calls
// to proceed. Note: cancelling a merely delayed (rather than dropped) FrameKEMRatchetReq
// can desynchronize epochs if the peer later receives and processes it.
func (s *Session) CancelPendingKEMRatchet() {
	if s == nil || !s.suite.valid() {
		return
	}
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.pendingRatchetSK != nil {
		s.pendingRatchetSK.destroy()
		s.pendingRatchetSK = nil
	}
	s.pendingNextEpoch = 0
}

// Seal encrypts an application data frame (FrameData = 0x10) under the current send epoch.
// Returns pqc.ErrInvalidInput while an outbound KEM ratchet request is awaiting a response.
func (s *Session) Seal(plaintext, aad []byte) ([]byte, error) {
	if s == nil || !s.suite.valid() {
		return nil, pqc.ErrInvalidKey
	}
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.destroyed {
		return nil, pqc.ErrKeyDestroyed
	}
	if len(plaintext) > maxTransportPayload {
		return nil, pqc.ErrMessageTooLarge
	}
	s.clearStalePendingLocked()
	if s.pendingRatchetSK != nil {
		return nil, pqc.ErrInvalidInput
	}
	frame, err := s.sealFrameLocked(FrameData, plaintext, aad)
	if err != nil {
		return nil, err
	}
	s.sendBytes += uint64(len(plaintext))
	return frame, nil
}

// SymmetricRekey emits a FrameRekeySym (0x11) frame and advances the outbound symmetric epoch key.
// Returns pqc.ErrInvalidInput while an outbound KEM ratchet request is awaiting a response.
func (s *Session) SymmetricRekey(aad []byte) ([]byte, error) {
	if s == nil || !s.suite.valid() {
		return nil, pqc.ErrInvalidKey
	}
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.destroyed {
		return nil, pqc.ErrKeyDestroyed
	}
	s.clearStalePendingLocked()
	if s.pendingRatchetSK != nil {
		return nil, pqc.ErrInvalidInput
	}
	if s.sendEpoch == math.MaxUint64 {
		return nil, pqc.ErrMessageTooLarge
	}
	frame, err := s.sealFrameLocked(FrameRekeySym, nil, aad)
	if err != nil {
		return nil, err
	}
	rotateSymmetricKey(&s.sendKey, s.sendEpoch)
	s.sendEpoch++
	s.sendCounter = 0
	s.sendBytes = 0
	return frame, nil
}

// StartKEMRatchet emits a FrameKEMRatchetReq (0x12) carrying a fresh ephemeral KEM public key
// to achieve post-compromise security (PCS) recovery on the next epoch.
func (s *Session) StartKEMRatchet(aad []byte) ([]byte, error) {
	if s == nil || !s.suite.valid() {
		return nil, pqc.ErrInvalidKey
	}
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.destroyed {
		return nil, pqc.ErrKeyDestroyed
	}
	s.clearStalePendingLocked()
	if s.pendingRatchetSK != nil {
		return nil, pqc.ErrInvalidInput
	}
	maxEpoch := max(s.sendEpoch, s.recvEpoch)
	if maxEpoch == math.MaxUint64 {
		return nil, pqc.ErrMessageTooLarge
	}
	nextEpoch := maxEpoch + 1
	ephSK, err := s.suite.kem.generate()
	if err != nil {
		return nil, err
	}
	pkBytes := ephSK.public().bytes()
	payload := make([]byte, 8+len(pkBytes))
	binary.BigEndian.PutUint64(payload[0:8], nextEpoch)
	copy(payload[8:], pkBytes)

	frame, err := s.sealFrameLocked(FrameKEMRatchetReq, payload, aad)
	if err != nil {
		ephSK.destroy()
		return nil, err
	}
	s.pendingRatchetSK = ephSK
	s.pendingNextEpoch = nextEpoch
	return frame, nil
}

// OpenResult describes the outcome of authenticating an inbound transport frame.
type OpenResult struct {
	FrameType FrameType
	Plaintext []byte
	// Response is populated with a FrameKEMRatchetResp frame when FrameType == FrameKEMRatchetReq.
	Response []byte
}

// Open authenticates and decrypts an inbound application FrameData (0x10) frame.
// Control frames (rekey/ratchet) are rejected before authenticating or mutating session state;
// use Receive to process control frames.
func (s *Session) Open(frame, aad []byte) ([]byte, error) {
	if s == nil || !s.suite.valid() {
		return nil, pqc.ErrInvalidKey
	}
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.destroyed {
		return nil, pqc.ErrKeyDestroyed
	}
	if len(frame) < transportHdrSize+totalTagLen {
		return nil, pqc.ErrOpenFailed
	}
	if err := verifyFixedHeader(frame[:fixedHeaderSize], s.suite.id); err != nil {
		return nil, err
	}
	if FrameType(frame[9]) != FrameData {
		return nil, pqc.ErrOpenFailed
	}
	_, pt, err := s.openFrameLocked(frame, aad)
	if err != nil {
		return nil, err
	}
	return pt, nil
}

// Receive authenticates any transport frame (data, symmetric rekey, or asymmetric KEM ratchet).
func (s *Session) Receive(frame, aad []byte) (OpenResult, error) {
	if s == nil || !s.suite.valid() {
		return OpenResult{}, pqc.ErrInvalidKey
	}
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.destroyed {
		return OpenResult{}, pqc.ErrKeyDestroyed
	}
	ft, pt, err := s.openFrameLocked(frame, aad)
	if err != nil {
		return OpenResult{}, err
	}
	return s.dispatchFrameLocked(ft, pt, aad)
}

// +checklocks:s.mu
func (s *Session) dispatchFrameLocked(ft FrameType, pt, aad []byte) (OpenResult, error) {
	switch ft {
	case FrameData:
		return OpenResult{FrameType: FrameData, Plaintext: pt}, nil
	case FrameRekeySym:
		if len(pt) != 0 || s.recvEpoch == math.MaxUint64 {
			return OpenResult{}, pqc.ErrOpenFailed
		}
		rotateSymmetricKey(&s.recvKey, s.recvEpoch)
		s.recvEpoch++
		s.recvWindow.reset()
		s.clearStalePendingLocked()
		return OpenResult{FrameType: FrameRekeySym}, nil
	case FrameKEMRatchetReq:
		resp, err := s.handleKEMRatchetReqLocked(pt, aad)
		if err != nil {
			return OpenResult{}, err
		}
		return OpenResult{FrameType: FrameKEMRatchetReq, Response: resp}, nil
	case FrameKEMRatchetResp:
		if err := s.handleKEMRatchetRespLocked(pt); err != nil {
			return OpenResult{}, err
		}
		return OpenResult{FrameType: FrameKEMRatchetResp}, nil
	default:
		clearBytes(pt)
		return OpenResult{}, pqc.ErrOpenFailed
	}
}

// +checklocks:s.mu
func (s *Session) handleKEMRatchetReqLocked(pt, aad []byte) ([]byte, error) {
	if len(pt) != 8+s.suite.kem.pkSize() {
		return nil, pqc.ErrOpenFailed
	}
	s.clearStalePendingLocked()
	if s.pendingRatchetSK != nil && s.initiator {
		return nil, pqc.ErrOpenFailed
	}
	nextEpoch := binary.BigEndian.Uint64(pt[0:8])
	if nextEpoch <= max(s.sendEpoch, s.recvEpoch) {
		return nil, pqc.ErrOpenFailed
	}
	rpk, err := s.suite.kem.parsePublic(pt[8:])
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	ss, ct := rpk.encapsulate()
	defer clearBytes(ss)

	respPayload := make([]byte, 8+len(ct))
	binary.BigEndian.PutUint64(respPayload[0:8], nextEpoch)
	copy(respPayload[8:], ct)
	respFrame, err := s.sealFrameLocked(FrameKEMRatchetResp, respPayload, aad)
	if err != nil {
		return nil, err
	}
	s.applyKEMRatchetLocked(nextEpoch, ss)
	return respFrame, nil
}

// +checklocks:s.mu
func (s *Session) handleKEMRatchetRespLocked(pt []byte) error {
	if s.pendingRatchetSK == nil || len(pt) != 8+s.suite.kem.ctSize() {
		return pqc.ErrOpenFailed
	}
	nextEpoch := binary.BigEndian.Uint64(pt[0:8])
	if nextEpoch != s.pendingNextEpoch {
		return pqc.ErrOpenFailed
	}
	ss, err := s.pendingRatchetSK.decapsulate(pt[8:])
	if err != nil {
		return pqc.ErrOpenFailed
	}
	defer clearBytes(ss)
	s.applyKEMRatchetLocked(nextEpoch, ss)
	return nil
}

// +checklocks:s.mu
func (s *Session) applyKEMRatchetLocked(nextEpoch uint64, ss []byte) {
	var epochBuf [8]byte
	binary.BigEndian.PutUint64(epochBuf[:], nextEpoch)
	var derived [96]byte
	xof := sha3.NewSHAKE256()
	_, _ = xof.Write([]byte(domKEMRatchet))
	_, _ = xof.Write(s.ratchetCK[:])
	_, _ = xof.Write(s.channelBinding[:])
	_, _ = xof.Write(epochBuf[:])
	_, _ = xof.Write(ss)
	_, _ = xof.Read(derived[:])

	clearBytes(s.ratchetCK[:])
	clearBytes(s.sendKey[:])
	clearBytes(s.recvKey[:])
	copy(s.ratchetCK[:], derived[0:32])
	if s.initiator {
		copy(s.sendKey[:], derived[32:64])
		copy(s.recvKey[:], derived[64:96])
	} else {
		copy(s.recvKey[:], derived[32:64])
		copy(s.sendKey[:], derived[64:96])
	}
	clearBytes(derived[:])

	if s.pendingRatchetSK != nil {
		s.pendingRatchetSK.destroy()
		s.pendingRatchetSK = nil
	}
	s.pendingNextEpoch = 0
	s.sendEpoch = nextEpoch
	s.recvEpoch = nextEpoch
	s.sendCounter = 0
	s.sendBytes = 0
	s.recvWindow.reset()
}

// +checklocks:s.mu
func (s *Session) sealFrameLocked(ft FrameType, payload, aad []byte) ([]byte, error) {
	limit := HardMaxMessagesPerEpoch
	if ft != FrameData {
		limit += hardControlHeadroom
	}
	if s.sendCounter >= limit {
		return nil, pqc.ErrMessageTooLarge
	}
	hdr := s.encodeTransportHeaderLocked(ft, s.sendEpoch, s.sendCounter, uint32(len(payload))) //nolint:gosec // bounded by maxTransportPayload
	nonce := buildTransportNonce(s.sendDirByte(), ft, s.sendEpoch, s.sendCounter)
	aadBuf := buildTransportAAD(hdr[:], s.channelBinding, aad)
	ct, err := sealCMT4(&s.sendKey, &nonce, aadBuf, payload)
	if err != nil {
		return nil, err
	}
	s.sendCounter++
	out := make([]byte, transportHdrSize+len(ct))
	copy(out[:transportHdrSize], hdr[:])
	copy(out[transportHdrSize:], ct)
	return out, nil
}

// +checklocks:s.mu
func (s *Session) openFrameLocked(frame, aad []byte) (FrameType, []byte, error) {
	if len(frame) < transportHdrSize+totalTagLen {
		return 0, nil, pqc.ErrOpenFailed
	}
	if err := verifyFixedHeader(frame[:fixedHeaderSize], s.suite.id); err != nil {
		return 0, nil, err
	}
	ft := FrameType(frame[9])
	epoch := binary.BigEndian.Uint64(frame[10:18])
	counter := binary.BigEndian.Uint64(frame[18:26])
	bodyLen := binary.BigEndian.Uint32(frame[26:30])

	payloadAndTag := frame[transportHdrSize:]
	if epoch != s.recvEpoch || uint64(bodyLen) > maxTransportPayload {
		return 0, nil, pqc.ErrOpenFailed
	}
	if uint64(len(payloadAndTag)) != uint64(bodyLen)+totalTagLen {
		return 0, nil, pqc.ErrOpenFailed
	}
	if !s.recvWindow.check(counter) {
		return 0, nil, pqc.ErrOpenFailed
	}
	nonce := buildTransportNonce(s.recvDirByte(), ft, epoch, counter)
	aadBuf := buildTransportAAD(frame[:transportHdrSize], s.channelBinding, aad)
	pt, err := openCMT4(&s.recvKey, &nonce, aadBuf, payloadAndTag)
	if err != nil {
		return 0, nil, pqc.ErrOpenFailed
	}
	// Mutate anti-replay bitmap ONLY after AEAD authentication succeeds.
	s.recvWindow.mark(counter)
	return ft, pt, nil
}

func (s *Session) sendDirByte() byte {
	if s.initiator {
		return 0x00
	}
	return 0x01
}

func (s *Session) recvDirByte() byte {
	if s.initiator {
		return 0x01
	}
	return 0x00
}

// +checklocks:s.mu
func (s *Session) encodeTransportHeaderLocked(ft FrameType, epoch, counter uint64, ptLen uint32) [transportHdrSize]byte {
	var hdr [transportHdrSize]byte
	fh := encodeFixedHeader(s.suite.id)
	copy(hdr[:fixedHeaderSize], fh[:])
	hdr[9] = byte(ft)
	binary.BigEndian.PutUint64(hdr[10:18], epoch)
	binary.BigEndian.PutUint64(hdr[18:26], counter)
	binary.BigEndian.PutUint32(hdr[26:30], ptLen)
	return hdr
}

func buildTransportNonce(dir byte, ft FrameType, epoch, counter uint64) [aeadNonceLen]byte {
	var nonce [aeadNonceLen]byte
	nonce[0] = dir
	nonce[1] = byte(ft)
	binary.BigEndian.PutUint16(nonce[2:4], uint16(epoch&0xFFFF))
	binary.BigEndian.PutUint64(nonce[4:12], counter)
	return nonce
}

func buildTransportAAD(hdr []byte, cb [symKeySize]byte, userAAD []byte) []byte {
	out := make([]byte, 0, len(hdr)+len(cb)+8+len(userAAD))
	out = append(out, hdr...)
	out = append(out, cb[:]...)
	out = binary.BigEndian.AppendUint64(out, uint64(len(userAAD)))
	return append(out, userAAD...)
}

func rotateSymmetricKey(key *[symKeySize]byte, epoch uint64) {
	var epochBuf [8]byte
	binary.BigEndian.PutUint64(epochBuf[:], epoch)
	var next [symKeySize]byte
	xof := sha3.NewSHAKE256()
	_, _ = xof.Write([]byte(domSymRekey))
	_, _ = xof.Write(key[:])
	_, _ = xof.Write(epochBuf[:])
	_, _ = xof.Read(next[:])
	clearBytes(key[:])
	*key = next
	clearBytes(next[:])
}

// Destroy wipes all directional keys, ratchet chain keys, channel binding, and pending KEM keys.
func (s *Session) Destroy() {
	if s == nil {
		return
	}
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.destroyed {
		return
	}
	clearBytes(s.sendKey[:])
	clearBytes(s.recvKey[:])
	clearBytes(s.ratchetCK[:])
	clearBytes(s.channelBinding[:])
	if s.pendingRatchetSK != nil {
		s.pendingRatchetSK.destroy()
		s.pendingRatchetSK = nil
	}
	s.recvWindow.reset()
	s.destroyed = true
}
