package cascade

import (
	"bytes"
	"crypto/cipher"
	"encoding/binary"
	"sync"
	"sync/atomic"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/subtleext"
)

// EventKind identifies the type of authenticated inbound datagram frame returned by Session.Open.
type EventKind uint8

// Inbound datagram event kinds.
const (
	// EventData carries encrypted application payload bytes.
	EventData EventKind = iota + 1
	// EventAppControl carries encrypted upper-layer control bytes (such as ACK/window/FEC metadata).
	EventAppControl
	// EventKEMRatchetInit signals an authenticated peer PQ KEM ratchet initiation requiring AppendKEMRatchetResp.
	EventKEMRatchetInit
	// EventKEMRatchetComplete signals that an outbound PQ KEM ratchet response verified and advanced sendEpoch.
	EventKEMRatchetComplete
	// EventClose signals graceful peer shutdown.
	EventClose
	// EventPadding signals discarded padding bytes (or an ignored lower-priority simultaneous ratchet init).
	EventPadding
)

// Event describes an authenticated inbound datagram frame returned by Session.Open or Session.AppendOpen.
type Event struct {
	Kind              EventKind
	Epoch             uint32
	Seq               uint64
	PeerJustConfirmed bool   // true on R's exact first authenticated inbound transport frame
	RatchetInit       []byte // raw payload (ratchetID || E_r || ek_r) on EventKEMRatchetInit
}

// SessionInfo captures immutable handshake metadata returned by Handshake.Finish.
type SessionInfo struct {
	Suite          Suite
	Pattern        Pattern
	PeerStatic     *StaticPublicKey
	UsedPSK        bool
	TranscriptHash [64]byte
}

// Session represents an authenticated CascadePQS v3 transport session supporting
// either full-duplex datagram mode or OAE2 stream mode under an irreversible mode lock.
type Session struct {
	initialized    bool
	suite          Suite
	usedPSK        bool
	headerMask     bool
	localStaticRaw []byte // zeroize:public
	peerStaticRaw  []byte // zeroize:public

	modeAtomic      atomic.Uint32
	destroyedAtomic atomic.Bool

	// Lock ordering: recvMu -> sendMu -> metaMu.
	recvMu sync.Mutex
	// +checklocks:recvMu
	initiator bool
	// +checklocks:recvMu
	replayWindow uint64
	// +checklocks:recvMu
	localStaticLower bool
	// +checklocks:recvMu
	recv recvState

	sendMu sync.Mutex
	// +checklocks:sendMu
	send sendState

	metaMu sync.RWMutex
	// +checklocks:metaMu
	destroyed bool
	// +checklocks:metaMu
	mode uint8
	// +checklocks:metaMu
	peerConfirmed bool
	// +checklocks:metaMu
	metaCore pqsSessionCoreState
	// +checklocks:metaMu
	nextPSK [32]byte
	// +checklocks:metaMu
	nextPSKID [8]byte
}

type sessionInitParams struct {
	suite          Suite
	initiator      bool
	usedPSK        bool
	headerMask     bool
	replayWindow   uint64
	localStaticRaw []byte
	peerStaticRaw  []byte
	keys           *splitKeys
	core           pqsSessionCoreState
}

func newSession(p sessionInitParams) (*Session, error) {
	cmp := bytes.Compare(p.localStaticRaw, p.peerStaticRaw)
	localLower := cmp < 0 || (cmp == 0 && p.initiator)
	sendChain, recvChain := &p.keys.cI2R, &p.keys.cR2I
	sendHP, recvHP := &p.keys.kHPI2R, &p.keys.kHPR2I
	if !p.initiator {
		sendChain, recvChain = &p.keys.cR2I, &p.keys.cI2R
		sendHP, recvHP = &p.keys.kHPR2I, &p.keys.kHPI2R
	}
	var sSend sendState
	sSend.core = p.core
	if err := sSend.initEpoch(sendEpochInit{
		suite: p.suite, epoch: 0, chain0: sendChain, hpKey: sendHP, headerMask: p.headerMask,
	}); err != nil {
		return nil, err
	}
	var sRecv recvState
	sRecv.core = p.core
	sRecv.rRoot = p.keys.rRoot
	sRecv.nextRatchetID = 1
	sRecv.streamCore = pqsStreamCoreState{PeerConfirmed: p.core.PeerConfirmed}
	if err := sRecv.curSlot.init(epochSlotInit{
		suite: p.suite, epoch: 0, chain0: recvChain, hpKey: recvHP,
		headerMask: p.headerMask, replayWin: p.replayWindow,
	}); err != nil {
		sSend.destroy()
		sRecv.destroy()
		return nil, err
	}
	return &Session{
		initialized:      true,
		suite:            p.suite.clone(),
		initiator:        p.initiator,
		usedPSK:          p.usedPSK,
		headerMask:       p.headerMask,
		replayWindow:     p.replayWindow,
		localStaticLower: localLower,
		localStaticRaw:   append([]byte(nil), p.localStaticRaw...),
		peerStaticRaw:    append([]byte(nil), p.peerStaticRaw...),
		recv:             sRecv,
		send:             sSend,
		mode:             modeCoreUnbound,
		peerConfirmed:    p.core.PeerConfirmed,
		metaCore:         p.core,
		nextPSK:          p.keys.nextPSK,
		nextPSKID:        p.keys.nextPSKID,
	}, nil
}

// PeerConfirmed reports whether the peer's static key has been cryptographically confirmed.
// It starts true on the initiator and false on the responder, flipping to true on the
// responder's first authenticated inbound transport frame.
func (s *Session) PeerConfirmed() bool {
	if s == nil || !s.initialized {
		return false
	}
	s.metaMu.RLock()
	defer s.metaMu.RUnlock()
	return !s.destroyed && s.peerConfirmed
}

// NextPSK exports the 32-byte resumption PSK and 8-byte identifier bound to this session.
// On a responder, NextPSK returns ErrNotConfirmed until PeerConfirmed() is true.
func (s *Session) NextPSK() (psk [32]byte, id [8]byte, err error) {
	if s == nil || !s.initialized {
		return psk, id, pqc.ErrInvalidKey
	}
	s.metaMu.RLock()
	destroyed := s.destroyed || s.metaCore.Failed
	canExport := !destroyed && canExportNextPSKCore(s.metaCore)
	if canExport {
		psk = s.nextPSK
		id = s.nextPSKID
	}
	s.metaMu.RUnlock()
	if destroyed {
		return psk, id, pqc.ErrKeyDestroyed
	}
	if !canExport {
		return psk, id, ErrNotConfirmed
	}
	return psk, id, nil
}

// Security returns the live security metadata for s, dynamically adjusting AttrINDDollar,
// AttrPAKE, and AttrPCS according to the negotiated PSK mode, HeaderMask, and locked mode.
func (s *Session) Security() pqc.Security {
	if s == nil || !s.initialized || !s.suite.valid() {
		return pqc.Security{}
	}
	sec := s.suite.Security()
	if !s.usedPSK {
		sec.Attrs &^= pqc.AttrPAKE
	}
	s.metaMu.RLock()
	mode := s.mode
	s.metaMu.RUnlock()

	if mode == modeCoreDatagram && s.headerMask {
		sec.Attrs |= pqc.AttrINDDollar
	}
	if mode == modeCoreStream {
		sec.Attrs &^= pqc.AttrPCS
	}
	return sec
}

// Destroy wipes all send, receive, ratchet, header-masking, and NextPSK secrets from s.
// Repeated calls are idempotent.
//
//go:noinline
func (s *Session) Destroy() {
	if s == nil {
		return
	}
	s.recvMu.Lock()
	s.sendMu.Lock()
	s.metaMu.Lock()
	s.destroyAllLocked()
	s.metaMu.Unlock()
	s.sendMu.Unlock()
	s.recvMu.Unlock()
}

// +checklocks:s.recvMu
// +checklocks:s.sendMu
// +checklocks:s.metaMu
func (s *Session) destroyAllLocked() {
	if s.destroyed {
		return
	}
	s.destroyedAtomic.Store(true)
	s.destroyed = true
	s.metaCore.Failed = true
	subtleext.Clear32(&s.nextPSK)
	subtleext.ClearBytes(s.nextPSKID[:])
	s.send.destroy()
	s.recv.destroy()
}

func (s *Session) checkDatagramState() error {
	if s == nil || !s.initialized {
		return pqc.ErrInvalidKey
	}
	if s.destroyedAtomic.Load() {
		return pqc.ErrKeyDestroyed
	}
	if s.modeAtomic.Load() == uint32(modeCoreStream) {
		return pqc.ErrInvalidInput
	}
	return nil
}

func (s *Session) ensureDatagramMode() error {
	if err := s.checkDatagramState(); err != nil {
		return err
	}
	if err := s.acquireDatagramMode(); err != nil {
		return err
	}
	return nil
}

func (s *Session) acquireDatagramMode() error {
	if s.modeAtomic.Load() == uint32(modeCoreDatagram) {
		return nil
	}
	s.recvMu.Lock()
	s.sendMu.Lock()
	s.metaMu.Lock()
	defer s.metaMu.Unlock()
	defer s.sendMu.Unlock()
	defer s.recvMu.Unlock()
	if s.destroyed {
		return pqc.ErrKeyDestroyed
	}
	step := stepAcquireDatagramModeCore(s.recv.core)
	if !step.Accepted {
		return pqc.ErrInvalidInput
	}
	s.recv.core = step.Next
	s.send.core.Mode = modeCoreDatagram
	s.metaCore.Mode = step.Next.Mode
	s.metaCore.HasStreamWriter = step.Next.HasStreamWriter
	s.metaCore.HasStreamReader = step.Next.HasStreamReader
	s.mode = modeCoreDatagram
	s.modeAtomic.Store(uint32(modeCoreDatagram))
	return nil
}

func (s *Session) markPeerConfirmed() {
	s.metaMu.Lock()
	if !s.destroyed {
		s.peerConfirmed = true
		s.metaCore.PeerConfirmed = true
	}
	s.metaMu.Unlock()
}

// Seal encrypts plaintext as a datagram FrameData packet bound to aad.
func (s *Session) Seal(plaintext, aad []byte) ([]byte, error) {
	return s.AppendSeal(nil, plaintext, aad)
}

// AppendSeal encrypts plaintext as a datagram FrameData packet and appends it to dst.
func (s *Session) AppendSeal(dst, plaintext, aad []byte) ([]byte, error) {
	return s.appendDatagramFrame(dst, frameCoreData, plaintext, aad)
}

// SealControl encrypts ctrl as a datagram FrameAppControl packet bound to aad.
func (s *Session) SealControl(ctrl, aad []byte) ([]byte, error) {
	return s.AppendSealControl(nil, ctrl, aad)
}

// AppendSealControl encrypts ctrl as a datagram FrameAppControl packet and appends it to dst.
func (s *Session) AppendSealControl(dst, ctrl, aad []byte) ([]byte, error) {
	return s.appendDatagramFrame(dst, frameCoreAppControl, ctrl, aad)
}

// AppendClose emits an encrypted datagram FrameClose packet and appends it to dst.
func (s *Session) AppendClose(dst, aad []byte) ([]byte, error) {
	return s.appendDatagramFrame(dst, frameCoreClose, nil, aad)
}

// AppendPadding emits an encrypted datagram FramePadding packet of n bytes and appends it to dst.
func (s *Session) AppendPadding(dst []byte, n int, aad []byte) ([]byte, error) {
	if n < 0 {
		return nil, pqc.ErrInvalidInput
	}
	if s == nil || !s.initialized {
		return nil, pqc.ErrInvalidKey
	}
	if n > s.suite.maxDatagramPlaintext() {
		return nil, pqc.ErrMessageTooLarge
	}
	pad := make([]byte, n)
	return s.appendDatagramFrame(dst, frameCorePadding, pad, aad)
}

func (s *Session) appendDatagramFrame(dst []byte, frameType uint8, payload, aad []byte) ([]byte, error) {
	if err := s.checkDatagramState(); err != nil {
		return nil, err
	}
	if len(payload) > s.suite.maxDatagramPlaintext() {
		return nil, pqc.ErrMessageTooLarge
	}
	if err := checkAppendAlias(dst, datagramHeaderSize+1+len(payload)+s.suite.trTagSize(), payload, aad); err != nil {
		return nil, err
	}
	if err := s.acquireDatagramMode(); err != nil {
		return nil, err
	}
	s.sendMu.Lock()
	defer s.sendMu.Unlock()
	return s.sealValidatedDatagramLocked(dst, frameType, payload, aad)
}

// +checklocks:s.sendMu
func (s *Session) sealDatagramLocked(dst []byte, frameType uint8, payload, userAAD []byte) ([]byte, error) {
	totalOut := datagramHeaderSize + 1 + len(payload) + s.suite.trTagSize()
	if err := checkAppendAlias(dst, totalOut, payload, userAAD); err != nil {
		return nil, err
	}
	return s.sealValidatedDatagramLocked(dst, frameType, payload, userAAD)
}

// +checklocks:s.sendMu
func (s *Session) sealValidatedDatagramLocked(dst []byte, frameType uint8, payload, userAAD []byte) ([]byte, error) {
	if s.destroyedAtomic.Load() || s.send.failed || s.send.core.Failed {
		return nil, pqc.ErrKeyDestroyed
	}
	if s.send.core.SendSeq >= maxTransportSeq {
		step := stepDatagramSealCore(s.send.core, false)
		s.send.core = step.Next
		s.send.destroy()
		return nil, pqc.ErrMessageTooLarge
	}
	if err := s.send.ensureSegment(s.suite, s.send.core.SendSeq/segSizeCore); err != nil {
		step := stepDatagramSealCore(s.send.core, false)
		s.send.core = step.Next
		s.send.destroy()
		return nil, err
	}
	return s.sealDatagramPacketLocked(dst, frameType, payload, userAAD)
}

// +checklocks:s.sendMu
func (s *Session) sealDatagramPacketLocked(dst []byte, frameType uint8, payload, userAAD []byte) ([]byte, error) {
	pktEpoch := s.send.core.SendEpoch
	pktSeq := s.send.core.SendSeq
	var plainHdr [datagramHeaderSize]byte
	plainHdr[0] = byte(pktEpoch&0x03) << 6
	binary.BigEndian.PutUint64(plainHdr[1:datagramHeaderSize], pktSeq)
	aad := buildDatagramAAD(pktEpoch, &plainHdr, userAAD)

	inner := make([]byte, 1+len(payload))
	inner[0] = frameType
	copy(inner[1:], payload)
	defer subtleext.ClearBytes(inner)

	origLen := len(dst)
	totalOut := datagramHeaderSize + 1 + len(payload) + s.suite.trTagSize()
	dst = growAppendBuf(dst, totalOut)
	dst = append(dst, plainHdr[:]...)
	ctStart := len(dst)
	out, err := s.send.seg.seal(dst, inner, aad, pktSeq%segSizeCore)
	step := stepDatagramSealCore(s.send.core, err == nil)
	s.send.core = step.Next
	if !step.Accepted {
		if err == nil && len(out) > origLen {
			dst = out
		}
		subtleext.ClearBytes(dst[origLen:])
		s.send.destroy()
		if err != nil {
			return nil, err
		}
		return nil, pqc.ErrInvalidInput
	}
	if s.headerMask {
		ctAndTag := out[ctStart:]
		maskDatagramHeader(out[origLen:origLen+datagramHeaderSize], ctAndTag[len(ctAndTag)-16:], s.send.hpBlock)
	}
	s.send.epoch = s.send.core.SendEpoch
	s.send.seq = s.send.core.SendSeq
	return out, nil
}

func maskDatagramHeader(hdr, sample []byte, hpBlock cipher.Block) {
	var mask [datagramHeaderSize]byte
	var zero [datagramHeaderSize]byte
	cipher.NewCTR(hpBlock, sample).XORKeyStream(mask[:], zero[:])
	for i := range datagramHeaderSize {
		hdr[i] ^= mask[i]
	}
	subtleext.ClearBytes(mask[:])
}

func buildDatagramAAD(epoch uint32, plainHdr *[datagramHeaderSize]byte, userAAD []byte) []byte {
	aad := make([]byte, 0, 4+datagramHeaderSize+8+len(userAAD))
	var epBuf [4]byte
	binary.BigEndian.PutUint32(epBuf[:], epoch)
	aad = append(aad, epBuf[:]...)
	aad = append(aad, plainHdr[:]...)
	return appendLP64(aad, userAAD)
}

// Open authenticates and decrypts an incoming datagram packet bound to aad.
func (s *Session) Open(packet, aad []byte) (Event, []byte, error) {
	return s.AppendOpen(nil, packet, aad)
}

// AppendOpen authenticates and decrypts an incoming datagram packet bound to aad,
// appending any application or control payload to dst.
func (s *Session) AppendOpen(dst, packet, aad []byte) (Event, []byte, error) {
	if err := s.checkDatagramState(); err != nil {
		return Event{}, nil, err
	}
	minLen := datagramHeaderSize + 1 + s.suite.trTagSize()
	if len(packet) < minLen {
		return Event{}, nil, pqc.ErrOpenFailed
	}
	payloadLen := len(packet) - minLen
	if payloadLen > s.suite.maxDatagramPlaintext() {
		return Event{}, nil, pqc.ErrMessageTooLarge
	}
	if err := checkAppendAlias(dst, payloadLen, packet, aad); err != nil {
		return Event{}, nil, err
	}
	if err := s.acquireDatagramMode(); err != nil {
		return Event{}, nil, err
	}

	s.recvMu.Lock()
	defer s.recvMu.Unlock()
	if s.destroyedAtomic.Load() || s.recv.core.Failed {
		return Event{}, nil, pqc.ErrKeyDestroyed
	}
	return s.openDatagramLocked(dst, packet, aad)
}

type slotKind uint8

const (
	slotKindPending slotKind = 1
	slotKindCur     slotKind = 2
	slotKindPrev    slotKind = 3
)

type matchedPacket struct {
	kind   slotKind
	slot   *epochSlot
	epoch  uint32
	pktSeq uint64
	pt     []byte
}

// +checklocks:s.recvMu
func (s *Session) tryMatchSlotLocked(packet, aad []byte) (matchedPacket, bool) {
	if s.recv.core.HasPendingRecvEpoch {
		if pt, seq, ok := s.recv.pendingSlot.tryOpenPacket(s.suite, packet, aad, s.headerMask); ok {
			return matchedPacket{kind: slotKindPending, slot: &s.recv.pendingSlot, epoch: s.recv.pendingSlot.core.Epoch, pktSeq: seq, pt: pt}, true
		}
	}
	if pt, seq, ok := s.recv.curSlot.tryOpenPacket(s.suite, packet, aad, s.headerMask); ok {
		return matchedPacket{kind: slotKindCur, slot: &s.recv.curSlot, epoch: s.recv.curSlot.core.Epoch, pktSeq: seq, pt: pt}, true
	}
	if s.recv.core.HasPrevEpoch {
		if pt, seq, ok := s.recv.prevSlot.tryOpenPacket(s.suite, packet, aad, s.headerMask); ok {
			return matchedPacket{kind: slotKindPrev, slot: &s.recv.prevSlot, epoch: s.recv.prevSlot.core.Epoch, pktSeq: seq, pt: pt}, true
		}
	}
	return matchedPacket{}, false
}

// +checklocks:s.recvMu
func (s *Session) openDatagramLocked(dst, packet, aad []byte) (Event, []byte, error) {
	m, ok := s.tryMatchSlotLocked(packet, aad)
	if !ok {
		return Event{}, nil, pqc.ErrOpenFailed
	}
	defer subtleext.ClearBytes(m.pt)
	if len(m.pt) < 1 {
		return Event{}, nil, pqc.ErrOpenFailed
	}
	frameType := m.pt[0]
	payload := m.pt[1:]
	if !isValidDatagramFrame(frameType, payload) {
		return Event{}, nil, pqc.ErrOpenFailed
	}
	return s.dispatchAuthenticatedFrameLocked(dst, m, frameType, payload)
}

func isValidDatagramFrame(frameType uint8, payload []byte) bool {
	switch frameType {
	case frameCoreData, frameCoreAppControl, frameCorePadding, frameCoreKEMRatchetInit, frameCoreKEMRatchetResp:
		return true
	case frameCoreClose:
		return len(payload) == 0
	default:
		return false
	}
}

// +checklocks:s.recvMu
func (s *Session) commitSlotMatchLocked(m matchedPacket) (bool, error) {
	slotStep := m.slot.planAuthenticatedStep(m.pktSeq, s.replayWindow)
	if !slotStep.Accepted {
		return false, pqc.ErrOpenFailed
	}
	if m.kind == slotKindPending {
		return s.promotePendingRecvLocked(m, slotStep)
	}
	epochStep := stepDatagramEpochAuthCore(s.recv.core, m.kind == slotKindPrev)
	if !epochStep.Accepted {
		return false, pqc.ErrOpenFailed
	}
	m.slot.applyAuthenticatedStep(slotStep, m.pktSeq)
	s.recv.core = epochStep.Next
	if epochStep.EvictPrevEpoch {
		s.recv.prevSlot.destroy()
	}
	if epochStep.PeerJustConfirmed {
		s.markPeerConfirmed()
	}
	return epochStep.PeerJustConfirmed, nil
}

// +checklocks:s.recvMu
func (s *Session) dispatchAuthenticatedFrameLocked(dst []byte, m matchedPacket, frameType uint8, payload []byte) (Event, []byte, error) {
	switch frameType {
	case frameCoreKEMRatchetInit:
		return s.handleRatchetInitLocked(dst, m, payload)
	case frameCoreKEMRatchetResp:
		return s.handleRatchetRespLocked(dst, m, payload)
	}
	justConfirmed, err := s.commitSlotMatchLocked(m)
	if err != nil {
		return Event{}, nil, err
	}
	ev := Event{Epoch: m.epoch, Seq: m.pktSeq, PeerJustConfirmed: justConfirmed}
	switch frameType {
	case frameCoreData:
		ev.Kind = EventData
		return ev, append(dst, payload...), nil
	case frameCoreAppControl:
		ev.Kind = EventAppControl
		return ev, append(dst, payload...), nil
	case frameCoreClose:
		ev.Kind = EventClose
		return ev, dst, nil
	default:
		ev.Kind = EventPadding
		return ev, dst, nil
	}
}
