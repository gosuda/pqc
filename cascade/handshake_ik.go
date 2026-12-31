package cascade

import (
	"crypto/ecdh"
	"crypto/fips140"
	"crypto/rand"
	"encoding/binary"
	"errors"

	"gosuda.org/pqc"
	"gosuda.org/pqc/curve/decaf448"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/internal/wire"
)

// +checklocks:h.mu
func (h *Handshake) writeIKLocked(dst, appPayload []byte) ([]byte, error) {
	if !isExpectedFlightDirection(patternCoreIK, h.core.Initiator, h.core.Flight, true) {
		return nil, pqc.ErrInvalidInput
	}
	if h.core.Flight == 0 {
		return h.writeIKF1Locked(dst, appPayload)
	}
	return h.writeIKF2Locked(dst, appPayload)
}

// +checklocks:h.mu
func (h *Handshake) readIKLocked(flight []byte) ([]byte, error) {
	if !isExpectedFlightDirection(patternCoreIK, h.core.Initiator, h.core.Flight, false) {
		return nil, pqc.ErrInvalidInput
	}
	return h.readIKF2Locked(flight)
}

// +checklocks:h.mu
func (h *Handshake) ikF1LenLocked() int {
	prefixLen := wire.StartHeaderSize + h.suite.pk0Size()
	if h.suite.isCPace() {
		prefixLen += decaf448.ElementSize
	}
	innerPTLen := len(h.localIdentity.pub.raw) + 2 + len(h.pskHint)
	outerCTLen := h.suite.ekSize() + h.suite.ctSize() + innerPTLen + (len(h.suite.stages)+1)*h.suite.hsTagSize()
	return prefixLen + outerCTLen
}

// +checklocks:h.mu
func (h *Handshake) writeIKF1Locked(dst, appPayload []byte) ([]byte, error) {
	if len(appPayload) != 0 {
		return nil, pqc.ErrInvalidInput
	}
	if err := checkAppendAlias(dst, h.ikF1LenLocked(), appPayload, nil); err != nil {
		return nil, err
	}
	prefix, err := h.buildIKF1PrefixLocked()
	if err != nil {
		return nil, h.failFatalLocked(stepHandshakeWriteCore(h.core, false))
	}
	dks, ekI, err := h.generateEphemeralPQ()
	if err != nil {
		return nil, h.failFatalLocked(stepHandshakeWriteCore(h.core, false))
	}
	outerCT, err := h.sealIKF1LayersLocked(prefix, ekI)
	if err != nil {
		destroyKEMSlice(dks)
		return nil, h.failFatalLocked(stepHandshakeWriteCore(h.core, false))
	}
	dst = growAppendBuf(dst, len(prefix)+len(outerCT))
	dst = append(dst, prefix...)
	dst = append(dst, outerCT...)
	h.ephPQ = dks
	h.core = stepHandshakeWriteCore(h.core, true).Next
	return dst, nil
}

// +checklocks:h.mu
func (h *Handshake) buildIKF1PrefixLocked() ([]byte, error) {
	prefix := make([]byte, 0, wire.StartHeaderSize+decaf448.ElementSize+h.suite.pk0Size())
	prefix = append(prefix, h.startHeader[:]...)
	if h.suite.isCPace() {
		yi, err := h.genClientF1Stage0Locked()
		if err != nil {
			return nil, err
		}
		prefix = append(prefix, yi...)
		eI, err := decaf448.GenerateScalar()
		if err != nil {
			return nil, err
		}
		h.ephDecaf = eI
		eiBytes := eI.BasePublicKey().Bytes()
		return append(prefix, eiBytes[:]...), nil
	}
	eI, err := ecdh.P521().GenerateKey(rand.Reader)
	if err != nil {
		return nil, err
	}
	h.ephP521 = eI
	return append(prefix, eI.PublicKey().Bytes()...), nil
}

// +checklocks:h.mu
func (h *Handshake) sealIKF1LayersLocked(prefix, ekI []byte) ([]byte, error) {
	h.st.mixHash("ik.f1a", prefix)
	dhES, err := computeEphDH(h.suite, h.ephDecaf, h.ephP521, h.remoteStatic.raw[:h.suite.pk0Size()])
	if err != nil {
		return nil, err
	}
	defer subtleext.ClearBytes(dhES)
	if err := h.st.mixDH(dhES); err != nil {
		return nil, err
	}
	kOut, ivOut, err := h.st.deriveKeyIV("ik.f1o", h.suite.ivLen())
	if err != nil {
		return nil, err
	}
	defer subtleext.Clear32(&kOut)
	defer subtleext.ClearBytes(ivOut)
	aadOuter := h.st.h

	ssSR1, ctSR1, err := h.suite.stages[0].Encapsulate(h.remoteStatic.stagePKs[0])
	if err != nil {
		return nil, err
	}
	defer subtleext.ClearBytes(ssSR1)

	ekAndCT1 := make([]byte, 0, len(ekI)+len(ctSR1))
	ekAndCT1 = append(ekAndCT1, ekI...)
	ekAndCT1 = append(ekAndCT1, ctSR1...)
	h.st.mixHash("ik.f1b", ekAndCT1)
	if err := h.st.mixKey(ssSR1); err != nil {
		return nil, err
	}
	innerEnc, err := h.sealIKF1InnerLocked()
	if err != nil {
		return nil, err
	}
	outerPT := make([]byte, 0, len(ekAndCT1)+len(innerEnc))
	outerPT = append(outerPT, ekAndCT1...)
	outerPT = append(outerPT, innerEnc...)
	defer subtleext.ClearBytes(outerPT)

	outerCT, err := hsSeal(hsAEADInput{suite: h.suite, key: &kOut, iv: ivOut, aad: aadOuter[:]}, outerPT)
	if err != nil {
		return nil, err
	}
	h.st.mixHash("ik.f1c", outerCT)
	return outerCT, nil
}

// +checklocks:h.mu
func (h *Handshake) sealIKF1InnerLocked() ([]byte, error) {
	innerPT := make([]byte, 0, len(h.localIdentity.pub.raw)+2+len(h.pskHint))
	innerPT = append(innerPT, h.localIdentity.pub.raw...)
	innerPT, err := wire.AppendLP16(innerPT, h.pskHint)
	if err != nil {
		return nil, err
	}
	defer subtleext.ClearBytes(innerPT)

	if len(h.suite.stages) == 1 {
		return sealTranscriptBox(h.suite, &h.st, "ik.f1i", innerPT)
	}
	kS1, ivS1, err := h.st.deriveKeyIV("ik.f1s1", h.suite.ivLen())
	if err != nil {
		return nil, err
	}
	defer subtleext.Clear32(&kS1)
	defer subtleext.ClearBytes(ivS1)
	aadS1 := h.st.h

	ssSR2, ctSR2, err := h.suite.stages[1].Encapsulate(h.remoteStatic.stagePKs[1])
	if err != nil {
		return nil, err
	}
	defer subtleext.ClearBytes(ssSR2)
	h.st.mixHash("ik.f1b2", ctSR2)
	if err := h.st.mixKey(ssSR2); err != nil {
		return nil, err
	}
	innerDeep, err := sealTranscriptBox(h.suite, &h.st, "ik.f1i", innerPT)
	if err != nil {
		return nil, err
	}
	s1PT := make([]byte, 0, len(ctSR2)+len(innerDeep))
	s1PT = append(s1PT, ctSR2...)
	s1PT = append(s1PT, innerDeep...)
	defer subtleext.ClearBytes(s1PT)
	return hsSeal(hsAEADInput{suite: h.suite, key: &kS1, iv: ivS1, aad: aadS1[:]}, s1PT)
}

func sealTranscriptBox(s Suite, st *transcriptState, label string, pt []byte) ([]byte, error) {
	k, iv, err := st.deriveKeyIV(label, s.ivLen())
	if err != nil {
		return nil, err
	}
	defer subtleext.Clear32(&k)
	defer subtleext.ClearBytes(iv)
	return hsSeal(hsAEADInput{suite: s, key: &k, iv: iv, aad: st.h[:]}, pt)
}

func openTranscriptBox(s Suite, st *transcriptState, label string, ct []byte) ([]byte, error) {
	k, iv, err := st.deriveKeyIV(label, s.ivLen())
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	defer subtleext.Clear32(&k)
	defer subtleext.ClearBytes(iv)
	return hsOpen(hsAEADInput{suite: s, key: &k, iv: iv, aad: st.h[:]}, ct)
}

type ikF1Parsed struct {
	sh         [wire.StartHeaderSize]byte // zeroize:public
	st         transcriptState
	remoteYI   decaf448.DynamicPoint // zeroize:public
	remoteEI   []byte                // zeroize:public
	remoteEkI  [][]byte              // zeroize:public
	peerStatic *StaticPublicKey      // zeroize:public
	pskHint    []byte
}

func (p *ikF1Parsed) destroy() {
	p.st.destroy()
	subtleext.ClearBytes(p.pskHint)
	p.pskHint = nil
}

// +checklocks:h.mu
func (h *Handshake) readServerIKF1Locked(flight []byte) (ikF1Parsed, bool, error) {
	parsed, err := h.decryptIKF1AtomicLocked(flight)
	if err != nil {
		return ikF1Parsed{}, false, err
	}
	if h.pskResolver == nil {
		h.commitServerIKF1Locked(&parsed)
		return ikF1Parsed{}, false, nil
	}
	h.resolving = true
	return parsed, true, nil
}

// finishResolvedIKF1 invokes PSKResolver outside h.mu with the resolving guard active.
func (h *Handshake) finishResolvedIKF1(parsed *ikF1Parsed) error {
	hintCopy := append([]byte(nil), parsed.pskHint...)
	committed := false
	defer func() {
		subtleext.ClearBytes(hintCopy)
		if !committed {
			parsed.destroy()
			h.abortResolvedIKF1()
		}
	}()

	rawPSK, resErr := h.pskResolver(parsed.peerStatic, hintCopy)
	var pskCopy []byte
	if len(rawPSK) > 0 {
		pskCopy = make([]byte, len(rawPSK))
		copy(pskCopy, rawPSK)
	}
	subtleext.ClearBytes(rawPSK)
	defer subtleext.ClearBytes(pskCopy)

	var err error
	committed, err = h.commitResolvedIKF1(parsed, pskCopy, resErr)
	return err
}

func (h *Handshake) abortResolvedIKF1() {
	h.mu.Lock()
	defer h.mu.Unlock()
	h.resolving = false
	if !h.patternKnown {
		h.core = initHandshakeCore(patternCoreIK, false).Next
	}
	_ = h.failFatalLocked(failHandshakeCore(h.core))
}

func (h *Handshake) commitResolvedIKF1(parsed *ikF1Parsed, pskCopy []byte, resErr error) (bool, error) {
	h.mu.Lock()
	defer h.mu.Unlock()
	h.resolving = false
	if h.destroyed || h.core.Failed {
		return false, pqc.ErrKeyDestroyed
	}
	if err := h.applyResolvedPSKLocked(pskCopy, resErr); err != nil {
		return false, err
	}
	h.commitServerIKF1Locked(parsed)
	return true, nil
}

// +checklocks:h.mu
func (h *Handshake) decryptIKF1AtomicLocked(flight []byte) (ikF1Parsed, error) {
	prefixLen := wire.StartHeaderSize + h.suite.pk0Size()
	if h.suite.isCPace() {
		prefixLen += decaf448.ElementSize
	}
	if len(flight) < prefixLen+h.suite.hsTagSize() {
		return ikF1Parsed{}, pqc.ErrOpenFailed
	}
	remoteYI, remoteEI, err := parseIKF1Prefix(h.suite, flight[:prefixLen])
	if err != nil {
		return ikF1Parsed{}, pqc.ErrOpenFailed
	}
	var sh [wire.StartHeaderSize]byte
	copy(sh[:], flight[:wire.StartHeaderSize])
	stTmp, err := initTranscript(sh, h.context, h.localIdentity.pub.raw)
	if err != nil {
		return ikF1Parsed{}, pqc.ErrOpenFailed
	}
	eks, peerStatic, hint, err := h.openIKF1LayersLocked(&stTmp, flight[:prefixLen], flight[prefixLen:], remoteEI)
	if err != nil {
		stTmp.destroy()
		return ikF1Parsed{}, err
	}
	if h.pinnedRemote != nil && !peerStatic.Equal(h.pinnedRemote) {
		stTmp.destroy()
		subtleext.ClearBytes(hint)
		return ikF1Parsed{}, pqc.ErrOpenFailed
	}
	return ikF1Parsed{
		sh:         sh,
		st:         stTmp,
		remoteYI:   remoteYI,
		remoteEI:   remoteEI,
		remoteEkI:  eks,
		peerStatic: peerStatic,
		pskHint:    hint,
	}, nil
}

func parseIKF1Prefix(s Suite, prefix []byte) (decaf448.DynamicPoint, []byte, error) {
	off := wire.StartHeaderSize
	var yI decaf448.DynamicPoint
	if s.isCPace() {
		var err error
		yI, err = decaf448.NewDynamicPoint(prefix[off : off+decaf448.ElementSize])
		if err != nil {
			return decaf448.DynamicPoint{}, nil, pqc.ErrOpenFailed
		}
		off += decaf448.ElementSize
		if _, err := decaf448.NewBasePoint(prefix[off:]); err != nil {
			return decaf448.DynamicPoint{}, nil, pqc.ErrOpenFailed
		}
	} else {
		if _, err := ecdh.P521().NewPublicKey(prefix[off:]); err != nil {
			return decaf448.DynamicPoint{}, nil, pqc.ErrOpenFailed
		}
	}
	ei := make([]byte, len(prefix)-off)
	copy(ei, prefix[off:])
	return yI, ei, nil
}

// +checklocks:h.mu
func (h *Handshake) openIKF1LayersLocked(stTmp *transcriptState, prefix, outerCT, remoteEI []byte) ([][]byte, *StaticPublicKey, []byte, error) {
	stTmp.mixHash("ik.f1a", prefix)
	if err := h.mixServerIKDH0(stTmp, remoteEI); err != nil {
		return nil, nil, nil, pqc.ErrOpenFailed
	}
	outerPT, err := openTranscriptBox(h.suite, stTmp, "ik.f1o", outerCT)
	if err != nil {
		return nil, nil, nil, pqc.ErrOpenFailed
	}
	defer subtleext.ClearBytes(outerPT)
	return h.openIKF1OuterPlaintext(stTmp, outerPT, outerCT)
}

func (h *Handshake) mixServerIKDH0(stTmp *transcriptState, remoteEI []byte) error {
	dhES, err := h.localIdentity.dhStatic0(remoteEI)
	if err != nil {
		return err
	}
	defer subtleext.ClearBytes(dhES)
	return stTmp.mixDH(dhES)
}

func (h *Handshake) openIKF1OuterPlaintext(stTmp *transcriptState, outerPT, outerCT []byte) ([][]byte, *StaticPublicKey, []byte, error) {
	ekLen := h.suite.ekSize()
	ct1Len := h.suite.stages[0].CiphertextSize()
	if len(outerPT) < ekLen+ct1Len+h.suite.hsTagSize() {
		return nil, nil, nil, pqc.ErrOpenFailed
	}
	eks, err := h.parseAndValidateEK(outerPT[:ekLen])
	if err != nil {
		return nil, nil, nil, pqc.ErrOpenFailed
	}
	ctSR1 := outerPT[ekLen : ekLen+ct1Len]
	innerEnc := outerPT[ekLen+ct1Len:]

	stTmp.mixHash("ik.f1b", outerPT[:ekLen+ct1Len])
	if err := h.decapsAndMixStaticStage(stTmp, 0, ctSR1); err != nil {
		return nil, nil, nil, pqc.ErrOpenFailed
	}
	innerPT, err := h.openIKF1Inner(stTmp, innerEnc)
	if err != nil {
		return nil, nil, nil, pqc.ErrOpenFailed
	}
	defer subtleext.ClearBytes(innerPT)
	stTmp.mixHash("ik.f1c", outerCT)

	peerStatic, hint, err := parseIKF1InnerPT(h.suite, innerPT)
	if err != nil {
		return nil, nil, nil, pqc.ErrOpenFailed
	}
	return eks, peerStatic, hint, nil
}

func (h *Handshake) decapsAndMixStaticStage(stTmp *transcriptState, stageIdx int, ct []byte) error {
	ss, err := h.localIdentity.decapsStaticStage(stageIdx, ct)
	if err != nil {
		return err
	}
	defer subtleext.ClearBytes(ss)
	return stTmp.mixKey(ss)
}

func (h *Handshake) openIKF1Inner(stTmp *transcriptState, innerEnc []byte) ([]byte, error) {
	if len(h.suite.stages) == 1 {
		return openTranscriptBox(h.suite, stTmp, "ik.f1i", innerEnc)
	}
	s1PT, err := openTranscriptBox(h.suite, stTmp, "ik.f1s1", innerEnc)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	defer subtleext.ClearBytes(s1PT)
	ct2Len := h.suite.stages[1].CiphertextSize()
	if len(s1PT) < ct2Len+h.suite.hsTagSize() {
		return nil, pqc.ErrOpenFailed
	}
	ctSR2 := s1PT[:ct2Len]
	innerDeep := s1PT[ct2Len:]
	stTmp.mixHash("ik.f1b2", ctSR2)
	if err := h.decapsAndMixStaticStage(stTmp, 1, ctSR2); err != nil {
		return nil, pqc.ErrOpenFailed
	}
	return openTranscriptBox(h.suite, stTmp, "ik.f1i", innerDeep)
}

func parseIKF1InnerPT(s Suite, innerPT []byte) (*StaticPublicKey, []byte, error) {
	pkSize := s.spec.KEMPKSize
	if len(innerPT) < pkSize+2 {
		return nil, nil, pqc.ErrOpenFailed
	}
	hintLen := int(binary.BigEndian.Uint16(innerPT[pkSize : pkSize+2]))
	if hintLen > maxPSKHintLen || len(innerPT) != pkSize+2+hintLen {
		return nil, nil, pqc.ErrOpenFailed
	}
	peerStatic, err := s.parseStaticPublicKeyRaw(innerPT[:pkSize])
	if err != nil {
		return nil, nil, pqc.ErrOpenFailed
	}
	var hint []byte
	if hintLen > 0 {
		hint = make([]byte, hintLen)
		copy(hint, innerPT[pkSize+2:])
	}
	return peerStatic, hint, nil
}

// +checklocks:h.mu
func (h *Handshake) applyResolvedPSKLocked(pskCopy []byte, resErr error) error {
	pskBytes, usedPSK, modeStr, err := classifyResolvedPSK(h.suite, h.requirePSK, pskCopy, resErr)
	if err != nil {
		return err
	}
	defer subtleext.ClearBytes(pskBytes)
	kp, ks, err := derivePSKMaterial(pskBytes)
	if err != nil {
		subtleext.ClearBytes(kp[:])
		subtleext.ClearBytes(ks[:])
		return err
	}
	h.kPake = kp
	h.kSym = ks
	h.usedPSK = usedPSK
	h.modeStr = modeStr
	return nil
}

func acceptsResolvedPSK(s Suite, size int) bool {
	return size >= minFIPSPSKSize || (s.isCPace() && !fips140.Enforced())
}

func classifyResolvedPSK(s Suite, requirePSK bool, pskCopy []byte, resErr error) (psk []byte, usedPSK bool, modeStr string, err error) {
	if resErr == nil && len(pskCopy) > 0 {
		if acceptsResolvedPSK(s, len(pskCopy)) {
			out := make([]byte, len(pskCopy))
			copy(out, pskCopy)
			return out, true, "PSK", nil
		}
		// Treat an unusable PSK as missing so the first flight doesn't expose the lookup result.
		resErr = ErrPSKNotFound
	}
	if errors.Is(resErr, ErrPSKNotFound) || (resErr == nil && requirePSK) {
		dummy := make([]byte, minFIPSPSKSize)
		_, _ = rand.Read(dummy)
		return dummy, true, "PSK", nil
	}
	if resErr != nil {
		return nil, false, "", resErr
	}
	return make([]byte, 32), false, "NOPSK", nil
}

// +checklocks:h.mu
func (h *Handshake) commitServerIKF1Locked(parsed *ikF1Parsed) {
	initStep := initHandshakeCore(patternCoreIK, false)
	step := stepHandshakeReadF1Core(initStep.Next, true)
	h.patternKnown = true
	h.startHeader = parsed.sh
	h.core = step.Next
	h.st = parsed.st
	parsed.st = transcriptState{}
	h.remoteYI = parsed.remoteYI
	h.remoteEIBytes = parsed.remoteEI
	h.remoteEkI = parsed.remoteEkI
	h.remoteStatic = parsed.peerStatic
	subtleext.ClearBytes(parsed.pskHint)
	parsed.pskHint = nil
}
