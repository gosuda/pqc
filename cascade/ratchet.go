package cascade

import (
	"crypto/ecdh"
	"crypto/rand"
	"crypto/subtle"
	"encoding/binary"

	"gosuda.org/pqc"
	"gosuda.org/pqc/curve/decaf448"
	"gosuda.org/pqc/internal/subtleext"
)

type outboundRatchet struct {
	active    bool
	ratchetID uint32
	erBytes   []byte // zeroize:public
	ekrBytes  []byte // zeroize:public
	decafSK   *decaf448.Scalar
	p521SK    *ecdh.PrivateKey
	pqSKs     []pqc.KEMDecapsulator
}

//go:noinline
func (r *outboundRatchet) destroy() {
	if r == nil {
		return
	}
	if r.decafSK != nil {
		r.decafSK.Destroy()
		r.decafSK = nil
	}
	r.p521SK = nil
	for i := range r.pqSKs {
		if r.pqSKs[i] != nil {
			r.pqSKs[i].Destroy()
			r.pqSKs[i] = nil
		}
	}
	r.pqSKs = nil
	r.erBytes = nil
	r.ekrBytes = nil
	r.ratchetID = 0
	r.active = false
}

type inboundRatchet struct {
	active    bool
	ratchetID uint32
	raw       []byte   // zeroize:public
	erBytes   []byte   // zeroize:public
	ekrBytes  []byte   // zeroize:public
	ekrStages [][]byte // zeroize:public
}

//go:noinline
func (r *inboundRatchet) destroy() {
	if r == nil {
		return
	}
	subtleext.ClearBytes(r.raw)
	subtleext.ClearBytes(r.erBytes)
	subtleext.ClearBytes(r.ekrBytes)
	clearByteSlices(r.ekrStages)
	r.active = false
	r.ratchetID = 0
	r.raw = nil
	r.erBytes = nil
	r.ekrBytes = nil
	r.ekrStages = nil
}

// AppendKEMRatchetInit initiates a bilateral PQ KEM ratchet in datagram mode,
// appending the encrypted FrameKEMRatchetInit packet to dst.
func (s *Session) AppendKEMRatchetInit(dst, aad []byte) ([]byte, error) {
	if err := s.ensureDatagramMode(); err != nil {
		return nil, err
	}
	s.recvMu.Lock()
	defer s.recvMu.Unlock()
	s.sendMu.Lock()
	defer s.sendMu.Unlock()
	return s.appendKEMRatchetInitLocked(dst, aad)
}

// +checklocks:s.recvMu
// +checklocks:s.sendMu
func (s *Session) appendKEMRatchetInitLocked(dst, aad []byte) ([]byte, error) {
	if s.destroyedAtomic.Load() || s.recv.core.Failed || s.send.failed || s.send.core.Failed {
		return nil, pqc.ErrKeyDestroyed
	}
	ratchetID, step, err := s.prepareRatchetInitStepLocked()
	if err != nil {
		return nil, err
	}
	outInit, payload, err := s.generateRatchetInitPayload(ratchetID)
	if err != nil {
		return nil, err
	}
	out, err := s.sealDatagramLocked(dst, frameCoreKEMRatchetInit, payload, aad)
	if err != nil {
		outInit.destroy()
		return nil, err
	}
	s.recv.outbound = outInit
	s.recv.core = step.Next
	if s.recv.nextRatchetID == maxTransportEpoch {
		s.recv.ratchetIDExhausted = true
	} else {
		s.recv.nextRatchetID++
	}
	return out, nil
}

// +checklocks:s.recvMu
func (s *Session) prepareRatchetInitStepLocked() (uint32, pqsSessionStep, error) {
	if s.recv.ratchetIDExhausted || s.recv.nextRatchetID == 0 {
		return 0, pqsSessionStep{}, pqc.ErrStateExhausted
	}
	ratchetID := s.recv.nextRatchetID
	step := stepKEMRatchetInitSendCore(s.recv.core, ratchetID)
	if !step.Accepted {
		if step.ErrCode == errPQSOverflow {
			return 0, pqsSessionStep{}, pqc.ErrStateExhausted
		}
		return 0, pqsSessionStep{}, pqc.ErrInvalidInput
	}
	return ratchetID, step, nil
}

func (s *Session) generateRatchetInitPayload(ratchetID uint32) (outboundRatchet, []byte, error) {
	var decafSK *decaf448.Scalar
	var p521SK *ecdh.PrivateKey
	var erBytes []byte
	if s.suite.isCPace() {
		sc, err := decaf448.GenerateScalar()
		if err != nil {
			return outboundRatchet{}, nil, err
		}
		decafSK = sc
		raw := sc.BasePublicKey().Bytes()
		erBytes = append([]byte(nil), raw[:]...)
	} else {
		sk, err := ecdh.P521().GenerateKey(rand.Reader)
		if err != nil {
			return outboundRatchet{}, nil, err
		}
		p521SK = sk
		erBytes = append([]byte(nil), sk.PublicKey().Bytes()...)
	}
	pqSKs, ekrBytes, err := generateRatchetPQ(s.suite)
	if err != nil {
		if decafSK != nil {
			decafSK.Destroy()
		}
		return outboundRatchet{}, nil, err
	}
	payload := make([]byte, 4+len(erBytes)+len(ekrBytes))
	binary.BigEndian.PutUint32(payload[:4], ratchetID)
	copy(payload[4:4+len(erBytes)], erBytes)
	copy(payload[4+len(erBytes):], ekrBytes)
	return outboundRatchet{
		active:    true,
		ratchetID: ratchetID,
		erBytes:   erBytes,
		ekrBytes:  ekrBytes,
		decafSK:   decafSK,
		p521SK:    p521SK,
		pqSKs:     pqSKs,
	}, payload, nil
}

func generateRatchetPQ(s Suite) ([]pqc.KEMDecapsulator, []byte, error) {
	dks := make([]pqc.KEMDecapsulator, len(s.stages))
	ek := make([]byte, 0, s.ekSize())
	for i, st := range s.stages {
		dk, err := st.GenerateKey()
		if err != nil {
			destroyKEMSlice(dks)
			return nil, nil, err
		}
		dks[i] = dk
		ek = append(ek, dk.PublicKey()...)
	}
	return dks, ek, nil
}

// AppendKEMRatchetResp responds to an authenticated EventKEMRatchetInit payload,
// installing pendingRecvEpoch while keeping the current sendEpoch until the peer's
// first authenticated packet under the new epoch arrives.
func (s *Session) AppendKEMRatchetResp(dst, ratchetInit, aad []byte) ([]byte, error) {
	if err := s.ensureDatagramMode(); err != nil {
		return nil, err
	}
	s.recvMu.Lock()
	defer s.recvMu.Unlock()
	s.sendMu.Lock()
	defer s.sendMu.Unlock()
	return s.appendKEMRatchetRespLocked(dst, ratchetInit, aad)
}

// +checklocks:s.recvMu
// +checklocks:s.sendMu
func (s *Session) appendKEMRatchetRespLocked(dst, ratchetInit, aad []byte) ([]byte, error) {
	if s.destroyedAtomic.Load() || s.recv.core.Failed || s.send.failed || s.send.core.Failed {
		return nil, pqc.ErrKeyDestroyed
	}
	step, err := s.validateRatchetRespStepLocked(ratchetInit)
	if err != nil {
		return nil, err
	}
	newEpoch := step.AssignedEpoch
	keys, payload, err := s.computeRatchetRespPayloadLocked(newEpoch)
	if err != nil {
		return nil, err
	}
	defer keys.clear()

	out, err := s.sealDatagramLocked(dst, frameCoreKEMRatchetResp, payload, aad)
	if err != nil {
		return nil, err
	}
	if err := s.installResponderPendingEpochLocked(step, newEpoch, &keys); err != nil {
		return nil, err
	}
	return out, nil
}

// +checklocks:s.recvMu
func (s *Session) validateRatchetRespStepLocked(ratchetInit []byte) (pqsSessionStep, error) {
	if !s.recv.inbound.active || subtle.ConstantTimeCompare(ratchetInit, s.recv.inbound.raw) != 1 {
		return pqsSessionStep{}, pqc.ErrInvalidInput
	}
	step := stepKEMRatchetRespSendCore(s.recv.core, s.recv.inbound.ratchetID)
	if !step.Accepted {
		return pqsSessionStep{}, pqc.ErrInvalidInput
	}
	return step, nil
}

// +checklocks:s.recvMu
func (s *Session) computeRatchetRespPayloadLocked(newEpoch uint32) (ratchetStepKeys, []byte, error) {
	er2, dhRaw, err := s.genRatchetRespStage0(s.recv.inbound.erBytes)
	if err != nil {
		return ratchetStepKeys{}, nil, err
	}
	defer subtleext.ClearBytes(dhRaw)

	ctR, ssR, err := s.encapsRatchetPQ(s.recv.inbound.ekrStages)
	if err != nil {
		return ratchetStepKeys{}, nil, err
	}
	defer clearByteSlices(ssR)

	keys, err := computeRatchetKeys(&s.recv.rRoot, ratchetKeyInput{
		RatchetID: s.recv.inbound.ratchetID,
		NewEpoch:  newEpoch,
		ER:        s.recv.inbound.erBytes,
		EKR:       s.recv.inbound.ekrBytes,
		ER2:       er2,
		CTR:       ctR,
		DHRaw:     dhRaw,
		PQSS:      ssR,
	})
	if err != nil {
		keys.clear()
		return ratchetStepKeys{}, nil, err
	}
	payload := make([]byte, 8+len(er2)+len(ctR)+confirmTagSize)
	binary.BigEndian.PutUint32(payload[0:4], s.recv.inbound.ratchetID)
	binary.BigEndian.PutUint32(payload[4:8], newEpoch)
	copy(payload[8:8+len(er2)], er2)
	copy(payload[8+len(er2):8+len(er2)+len(ctR)], ctR)
	copy(payload[8+len(er2)+len(ctR):], keys.confirmTag[:])
	return keys, payload, nil
}

func (s *Session) genRatchetRespStage0(peerER []byte) (er2, dhRaw []byte, err error) {
	if s.suite.isCPace() {
		sc, err := decaf448.GenerateScalar()
		if err != nil {
			return nil, nil, err
		}
		defer sc.Destroy()
		dhRaw, err = computeEphDH(s.suite, sc, nil, peerER)
		if err != nil {
			return nil, nil, err
		}
		raw := sc.BasePublicKey().Bytes()
		return append([]byte(nil), raw[:]...), dhRaw, nil
	}
	sk, err := ecdh.P521().GenerateKey(rand.Reader)
	if err != nil {
		return nil, nil, err
	}
	dhRaw, err = computeEphDH(s.suite, nil, sk, peerER)
	if err != nil {
		return nil, nil, err
	}
	return append([]byte(nil), sk.PublicKey().Bytes()...), dhRaw, nil
}

func (s *Session) encapsRatchetPQ(pks [][]byte) (ct []byte, ss [][]byte, err error) {
	ct = make([]byte, 0, s.suite.ctSize())
	ss = make([][]byte, len(s.suite.stages))
	for i, st := range s.suite.stages {
		shared, c, e := st.Encapsulate(pks[i])
		if e != nil {
			clearByteSlices(ss)
			return nil, nil, e
		}
		ss[i] = shared
		ct = append(ct, c...)
	}
	return ct, ss, nil
}

// +checklocks:s.recvMu
// +checklocks:s.sendMu
func (s *Session) installResponderPendingEpochLocked(step pqsSessionStep, newEpoch uint32, keys *ratchetStepKeys) error {
	sendChain, recvChain := &keys.cI2R, &keys.cR2I
	sendHP, recvHP := &keys.kHPI2R, &keys.kHPR2I
	if !s.initiator {
		sendChain, recvChain = &keys.cR2I, &keys.cI2R
		sendHP, recvHP = &keys.kHPR2I, &keys.kHPI2R
	}
	if err := s.recv.pendingSlot.init(epochSlotInit{
		suite: s.suite, epoch: newEpoch, chain0: recvChain, hpKey: recvHP,
		headerMask: s.headerMask, replayWin: s.replayWindow,
	}); err != nil {
		s.metaMu.Lock()
		s.destroyAllLocked()
		s.metaMu.Unlock()
		return err
	}
	if step.EvictPrevEpoch {
		s.recv.prevSlot.destroy()
	}
	s.recv.inbound.destroy()
	s.recv.rRoot = keys.rRootNext
	s.recv.pendingSendActive = true
	s.recv.pendingSendEpoch = newEpoch
	s.recv.pendingSendChain = *sendChain
	s.recv.pendingSendHPKey = *sendHP
	s.recv.core = step.Next
	return nil
}

// +checklocks:s.recvMu
func (s *Session) prospectiveCoreForMatchLocked(m matchedPacket) (pqsSessionCoreState, bool) {
	switch m.kind {
	case slotKindPending:
		step := stepDatagramPromotePendingCore(s.recv.core, s.replayWindow)
		return step.Next, step.Accepted
	case slotKindCur:
		step := stepDatagramEpochAuthCore(s.recv.core, false)
		return step.Next, step.Accepted
	default:
		return pqsSessionCoreState{}, false
	}
}

// +checklocks:s.recvMu
func (s *Session) handleRatchetInitLocked(dst []byte, m matchedPacket, payload []byte) (Event, []byte, error) {
	parsed, err := parseRatchetInitPayload(s.suite, payload)
	if err != nil {
		return Event{}, nil, pqc.ErrOpenFailed
	}
	if m.kind == slotKindPrev {
		return s.discardPrevSlotRatchetInitLocked(dst, m)
	}
	prospectiveCore, ok := s.prospectiveCoreForMatchLocked(m)
	if !ok || prospectiveCore.CurEpoch >= maxTransportEpoch {
		return Event{}, nil, pqc.ErrOpenFailed
	}
	step := stepKEMRatchetInitRecvCore(prospectiveCore, parsed.ratchetID, s.localStaticLower)
	if !step.Accepted {
		return Event{}, nil, pqc.ErrOpenFailed
	}
	return s.commitRatchetInitLocked(dst, m, parsed, step)
}

// +checklocks:s.recvMu
func (s *Session) discardPrevSlotRatchetInitLocked(dst []byte, m matchedPacket) (Event, []byte, error) {
	justConfirmed, err := s.commitSlotMatchLocked(m)
	if err != nil {
		return Event{}, nil, err
	}
	return Event{
		Kind:              EventPadding,
		Epoch:             m.epoch,
		Seq:               m.pktSeq,
		PeerJustConfirmed: justConfirmed,
	}, dst, nil
}

// +checklocks:s.recvMu
func (s *Session) commitRatchetInitLocked(dst []byte, m matchedPacket, parsed inboundRatchet, step pqsSessionStep) (Event, []byte, error) {
	justConfirmed, err := s.commitSlotMatchLocked(m)
	if err != nil {
		return Event{}, nil, err
	}
	ev := Event{Epoch: m.epoch, Seq: m.pktSeq, PeerJustConfirmed: justConfirmed}
	if step.IgnoreAsPadding {
		parsed.destroy()
		ev.Kind = EventPadding
		return ev, dst, nil
	}
	if step.ZeroizeOutboundInit {
		s.recv.outbound.destroy()
	}
	s.recv.inbound = parsed
	s.recv.core = step.Next
	ev.Kind = EventKEMRatchetInit
	ev.RatchetInit = append([]byte(nil), parsed.raw...)
	return ev, dst, nil
}

func parseRatchetInitPayload(s Suite, payload []byte) (inboundRatchet, error) {
	pk0Len := s.pk0Size()
	ekLen := s.ekSize()
	if len(payload) != 4+pk0Len+ekLen {
		return inboundRatchet{}, pqc.ErrOpenFailed
	}
	ratchetID := binary.BigEndian.Uint32(payload[:4])
	if ratchetID == 0 {
		return inboundRatchet{}, pqc.ErrOpenFailed
	}
	erBytes := payload[4 : 4+pk0Len]
	ekrBytes := payload[4+pk0Len:]
	if err := validateRatchetInitStage0(s, erBytes); err != nil {
		return inboundRatchet{}, err
	}
	stages, err := parseRatchetInitStages(s, ekrBytes)
	if err != nil {
		return inboundRatchet{}, err
	}
	return inboundRatchet{
		active:    true,
		ratchetID: ratchetID,
		raw:       append([]byte(nil), payload...),
		erBytes:   append([]byte(nil), erBytes...),
		ekrBytes:  append([]byte(nil), ekrBytes...),
		ekrStages: stages,
	}, nil
}

func validateRatchetInitStage0(s Suite, erBytes []byte) error {
	if s.isCPace() {
		if _, err := decaf448.NewBasePoint(erBytes); err != nil {
			return pqc.ErrOpenFailed
		}
		return nil
	}
	if _, err := ecdh.P521().NewPublicKey(erBytes); err != nil {
		return pqc.ErrOpenFailed
	}
	return nil
}

func parseRatchetInitStages(s Suite, ekrBytes []byte) ([][]byte, error) {
	stages := make([][]byte, len(s.stages))
	off := 0
	for i, st := range s.stages {
		end := off + st.PublicKeySize()
		if err := st.ValidatePublicKey(ekrBytes[off:end]); err != nil {
			return nil, pqc.ErrOpenFailed
		}
		stages[i] = append([]byte(nil), ekrBytes[off:end]...)
		off = end
	}
	return stages, nil
}

type ratchetRespFields struct {
	ratchetID uint32
	newEpoch  uint32
	er2       []byte
	ctR       []byte
	tag       []byte
}

func parseRatchetRespFields(s Suite, payload []byte) (ratchetRespFields, bool) {
	pk0Len := s.pk0Size()
	ctLen := s.ctSize()
	if len(payload) != 8+pk0Len+ctLen+confirmTagSize {
		return ratchetRespFields{}, false
	}
	return ratchetRespFields{
		ratchetID: binary.BigEndian.Uint32(payload[0:4]),
		newEpoch:  binary.BigEndian.Uint32(payload[4:8]),
		er2:       payload[8 : 8+pk0Len],
		ctR:       payload[8+pk0Len : 8+pk0Len+ctLen],
		tag:       payload[8+pk0Len+ctLen:],
	}, true
}

// +checklocks:s.recvMu
func (s *Session) prevalidateRatchetRespLocked(m matchedPacket, payload []byte) (ratchetRespFields, pqsSessionStep, bool) {
	if m.kind == slotKindPrev || !s.recv.outbound.active || s.recv.core.CurEpoch >= maxTransportEpoch {
		return ratchetRespFields{}, pqsSessionStep{}, false
	}
	rf, ok := parseRatchetRespFields(s.suite, payload)
	if !ok {
		return ratchetRespFields{}, pqsSessionStep{}, false
	}
	prospectiveCore, ok := s.prospectiveCoreForMatchLocked(m)
	if !ok || prospectiveCore.CurEpoch >= maxTransportEpoch {
		return ratchetRespFields{}, pqsSessionStep{}, false
	}
	expectedEpoch := prospectiveCore.CurEpoch + 1
	if rf.ratchetID != s.recv.outbound.ratchetID || rf.newEpoch != expectedEpoch {
		return ratchetRespFields{}, pqsSessionStep{}, false
	}
	step := stepKEMRatchetRespRecvCore(prospectiveCore, rf.ratchetID, rf.newEpoch, true)
	return rf, step, step.Accepted
}

// +checklocks:s.recvMu
func (s *Session) handleRatchetRespLocked(dst []byte, m matchedPacket, payload []byte) (Event, []byte, error) {
	rf, step, ok := s.prevalidateRatchetRespLocked(m, payload)
	if !ok {
		return Event{}, nil, pqc.ErrOpenFailed
	}
	keys, ok := s.deriveAndVerifyRatchetRespLocked(rf)
	if !ok {
		return Event{}, nil, pqc.ErrOpenFailed
	}
	defer keys.clear()

	justConfirmed, err := s.commitSlotMatchLocked(m)
	if err != nil {
		return Event{}, nil, err
	}
	if err := s.applyInitiatorRatchetCommitLocked(step, rf.newEpoch, &keys); err != nil {
		return Event{}, nil, err
	}
	return Event{
		Kind:              EventKEMRatchetComplete,
		Epoch:             m.epoch,
		Seq:               m.pktSeq,
		PeerJustConfirmed: justConfirmed,
	}, dst, nil
}

// +checklocks:s.recvMu
func (s *Session) deriveAndVerifyRatchetRespLocked(rf ratchetRespFields) (ratchetStepKeys, bool) {
	dhRaw, err := computeEphDH(s.suite, s.recv.outbound.decafSK, s.recv.outbound.p521SK, rf.er2)
	if err != nil {
		return ratchetStepKeys{}, false
	}
	defer subtleext.ClearBytes(dhRaw)

	ssR, err := decapsRatchetPQ(s.suite, s.recv.outbound.pqSKs, rf.ctR)
	if err != nil {
		return ratchetStepKeys{}, false
	}
	defer clearByteSlices(ssR)

	keys, err := computeRatchetKeys(&s.recv.rRoot, ratchetKeyInput{
		RatchetID: rf.ratchetID,
		NewEpoch:  rf.newEpoch,
		ER:        s.recv.outbound.erBytes,
		EKR:       s.recv.outbound.ekrBytes,
		ER2:       rf.er2,
		CTR:       rf.ctR,
		DHRaw:     dhRaw,
		PQSS:      ssR,
	})
	if err != nil {
		keys.clear()
		return ratchetStepKeys{}, false
	}
	if !verifyConfirmTag(rf.tag, &keys.confirmTag) {
		keys.clear()
		return ratchetStepKeys{}, false
	}
	return keys, true
}

func decapsRatchetPQ(s Suite, sks []pqc.KEMDecapsulator, ctR []byte) ([][]byte, error) {
	if len(sks) != len(s.stages) {
		return nil, pqc.ErrOpenFailed
	}
	ss := make([][]byte, len(s.stages))
	off := 0
	for i, st := range s.stages {
		end := off + st.CiphertextSize()
		shared, err := sks[i].Decapsulate(ctR[off:end])
		if err != nil {
			clearByteSlices(ss)
			return nil, pqc.ErrOpenFailed
		}
		ss[i] = shared
		off = end
	}
	return ss, nil
}

// +checklocks:s.recvMu
func (s *Session) applyInitiatorRatchetCommitLocked(step pqsSessionStep, newEpoch uint32, keys *ratchetStepKeys) error {
	sendChain, recvChain := &keys.cI2R, &keys.cR2I
	sendHP, recvHP := &keys.kHPI2R, &keys.kHPR2I
	if !s.initiator {
		sendChain, recvChain = &keys.cR2I, &keys.cI2R
		sendHP, recvHP = &keys.kHPR2I, &keys.kHPI2R
	}
	if err := s.recv.pendingSlot.init(epochSlotInit{
		suite: s.suite, epoch: newEpoch, chain0: recvChain, hpKey: recvHP,
		headerMask: s.headerMask, replayWin: s.replayWindow,
	}); err != nil {
		s.destroyFromRecvLocked()
		return err
	}
	s.sendMu.Lock()
	err := s.send.initEpoch(sendEpochInit{
		suite: s.suite, epoch: newEpoch, chain0: sendChain, hpKey: sendHP, headerMask: s.headerMask,
	})
	if err != nil {
		s.metaMu.Lock()
		s.destroyAllLocked()
		s.metaMu.Unlock()
		s.sendMu.Unlock()
		return err
	}
	s.sendMu.Unlock()
	if step.EvictPrevEpoch {
		s.recv.prevSlot.destroy()
	}
	s.recv.outbound.destroy()
	s.recv.rRoot = keys.rRootNext
	s.recv.core = step.Next
	return nil
}

// +checklocks:s.recvMu
func (s *Session) destroyFromRecvLocked() {
	s.sendMu.Lock()
	s.metaMu.Lock()
	s.destroyAllLocked()
	s.metaMu.Unlock()
	s.sendMu.Unlock()
}

// +checklocks:s.recvMu
func (s *Session) promotePendingRecvLocked(m matchedPacket, slotStep pqsEpochOpenStep) (bool, error) {
	promStep := stepDatagramPromotePendingCore(s.recv.core, s.replayWindow)
	if !promStep.Accepted {
		return false, pqc.ErrOpenFailed
	}
	if promStep.SwitchSendEpoch && s.recv.pendingSendActive {
		if err := s.activatePendingSendEpochLocked(); err != nil {
			return false, err
		}
	}
	m.slot.applyAuthenticatedStep(slotStep, m.pktSeq)
	s.recv.prevSlot.destroy()
	s.recv.prevSlot = s.recv.curSlot
	s.recv.curSlot = s.recv.pendingSlot
	s.recv.pendingSlot = epochSlot{}
	s.recv.core = promStep.Next
	if promStep.PeerJustConfirmed {
		s.markPeerConfirmed()
	}
	return promStep.PeerJustConfirmed, nil
}

// +checklocks:s.recvMu
func (s *Session) activatePendingSendEpochLocked() error {
	s.sendMu.Lock()
	err := s.send.initEpoch(sendEpochInit{
		suite: s.suite, epoch: s.recv.pendingSendEpoch,
		chain0: &s.recv.pendingSendChain, hpKey: &s.recv.pendingSendHPKey, headerMask: s.headerMask,
	})
	subtleext.ClearBytes(s.recv.pendingSendChain[:])
	subtleext.Clear32(&s.recv.pendingSendHPKey)
	s.recv.pendingSendActive = false
	if err != nil {
		s.metaMu.Lock()
		s.destroyAllLocked()
		s.metaMu.Unlock()
		s.sendMu.Unlock()
		return err
	}
	s.sendMu.Unlock()
	return nil
}
