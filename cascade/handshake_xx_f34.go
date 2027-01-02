package cascade

import (
	"math"

	"gosuda.org/pqc"
	"gosuda.org/pqc/curve/decaf448"
	"gosuda.org/pqc/internal/subtleext"
)

// +checklocks:h.mu
func (h *Handshake) writeXXF3Locked(dst, appPayload []byte) ([]byte, error) {
	if len(appPayload) != 0 && h.peer.kind != peerAny {
		return nil, pqc.ErrInvalidInput
	}
	eiInCTLen := 0
	if h.suite.isCPace() {
		eiInCTLen = decaf448.ElementSize
	}
	fixedLen := eiInCTLen + h.suite.ctSize() + h.suite.hsTagSize() +
		len(h.localIdentity.pub.raw) + confirmTagSize + h.suite.hsTagSize()
	if len(appPayload) > math.MaxInt-fixedLen {
		return nil, pqc.ErrMessageTooLarge
	}
	if err := checkAppendAlias(dst, fixedLen+len(appPayload), appPayload, nil); err != nil {
		return nil, err
	}
	block3A, ssSR, err := h.buildXXF3Block3ALocked()
	if err != nil {
		return nil, h.failFatalLocked(stepHandshakeWriteCore(h.core, false))
	}
	defer clearByteSlices(ssSR)
	h.st.mixHash("xx.f3a", block3A)

	if err := h.mixXXF3ClientKeysLocked(ssSR); err != nil {
		return nil, h.failFatalLocked(stepHandshakeWriteCore(h.core, false))
	}
	block3B, err := h.sealXXF3Block3BLocked(appPayload)
	if err != nil {
		return nil, h.failFatalLocked(stepHandshakeWriteCore(h.core, false))
	}
	h.st.mixHash("xx.f3b", block3B)

	dst = growAppendBuf(dst, len(block3A)+len(block3B))
	dst = append(dst, block3A...)
	dst = append(dst, block3B...)
	h.core = stepHandshakeWriteCore(h.core, true).Next
	return dst, nil
}

// +checklocks:h.mu
func (h *Handshake) buildXXF3Block3ALocked() (block3A []byte, ssSR [][]byte, err error) {
	kHyb2, ivHyb2, err := h.st.deriveKeyIV("xx.f3a", h.suite.ivLen())
	if err != nil {
		return nil, nil, err
	}
	defer subtleext.Clear32(&kHyb2)
	defer subtleext.ClearBytes(ivHyb2)

	var eiBytes []byte
	if h.suite.isCPace() {
		eI, eErr := decaf448.GenerateScalar()
		if eErr != nil {
			return nil, nil, eErr
		}
		h.ephDecaf = eI
		rawEI := eI.BasePublicKey().Bytes()
		eiBytes = rawEI[:]
	}
	ctSR, ssSR, err := h.encapsToStages(h.remoteStatic.stagePKs)
	if err != nil {
		return nil, nil, err
	}
	pt := make([]byte, 0, len(eiBytes)+len(ctSR))
	pt = append(pt, eiBytes...)
	pt = append(pt, ctSR...)
	defer subtleext.ClearBytes(pt)

	block3A, err = hsSeal(hsAEADInput{suite: h.suite, key: &kHyb2, iv: ivHyb2, aad: h.st.h[:]}, pt)
	if err != nil {
		clearByteSlices(ssSR)
		return nil, nil, err
	}
	return block3A, ssSR, nil
}

// +checklocks:h.mu
func (h *Handshake) mixXXF3ClientKeysLocked(ssSR [][]byte) error {
	pk0Len := h.suite.pk0Size()
	dhES, err := computeEphDH(h.suite, h.ephDecaf, h.ephP521, h.remoteStatic.raw[:pk0Len])
	if err != nil {
		return err
	}
	defer subtleext.ClearBytes(dhES)

	var dhEE []byte
	if h.suite.isCPace() {
		dhEE, err = computeEphDH(h.suite, h.ephDecaf, nil, h.remoteERBytes)
		if err != nil {
			return err
		}
		defer subtleext.ClearBytes(dhEE)
	}
	if h.ephDecaf != nil {
		h.ephDecaf.Destroy()
		h.ephDecaf = nil
	}
	h.ephP521 = nil

	if err := h.st.mixDH(dhES); err != nil {
		return err
	}
	if h.suite.isCPace() {
		if err := h.st.mixDH(dhEE); err != nil {
			return err
		}
	}
	return mixPQSS(&h.st, ssSR)
}

// +checklocks:h.mu
func (h *Handshake) sealXXF3Block3BLocked(appPayload []byte) ([]byte, error) {
	kAuth, ivAuth, err := h.st.deriveKeyIV("xx.f3b", h.suite.ivLen())
	if err != nil {
		return nil, err
	}
	defer subtleext.Clear32(&kAuth)
	defer subtleext.ClearBytes(ivAuth)

	confirmI, err := h.st.confirmTag("i1")
	if err != nil {
		return nil, err
	}
	defer subtleext.Clear32(&confirmI)

	pt := make([]byte, 0, len(h.localIdentity.pub.raw)+confirmTagSize+len(appPayload))
	pt = append(pt, h.localIdentity.pub.raw...)
	pt = append(pt, confirmI[:]...)
	pt = append(pt, appPayload...)
	defer subtleext.ClearBytes(pt)
	return hsSeal(hsAEADInput{suite: h.suite, key: &kAuth, iv: ivAuth, aad: h.st.h[:]}, pt)
}

// +checklocks:h.mu
func (h *Handshake) readXXF3Locked(flight []byte) ([]byte, error) {
	eiInCTLen := 0
	if h.suite.isCPace() {
		eiInCTLen = decaf448.ElementSize
	}
	block3ALen := eiInCTLen + h.suite.ctSize() + h.suite.hsTagSize()
	minBlock3BLen := h.suite.spec.KEMPKSize + confirmTagSize + h.suite.hsTagSize()
	if len(flight) < block3ALen+minBlock3BLen {
		return nil, h.recordXXBlock3AFailLocked()
	}
	block3A := flight[:block3ALen]
	block3B := flight[block3ALen:]

	stTmp := h.st
	defer stTmp.destroy()
	b3aPT, err := openXXBlock3A(h.suite, &stTmp, block3A, eiInCTLen)
	if err != nil {
		return nil, h.recordXXBlock3AFailLocked()
	}
	defer subtleext.ClearBytes(b3aPT)

	h.core = stepHandshakeXXF3ACore(h.core, true).Next
	if !canDecapsXXStaticCore(h.core) {
		return nil, h.failFatalLocked(stepHandshakeXXF3BCore(h.core, false))
	}
	peerStatic, appPayload, err := h.processXXBlock3BLocked(&stTmp, block3A, b3aPT, block3B)
	if err != nil {
		return nil, h.failFatalLocked(stepHandshakeXXF3BCore(h.core, false))
	}
	h.core = stepHandshakeXXF3BCore(h.core, true).Next
	h.st = stTmp
	stTmp = transcriptState{}
	h.remoteStatic = peerStatic
	return appPayload, nil
}

// +checklocks:h.mu
func (h *Handshake) recordXXBlock3AFailLocked() error {
	step := stepHandshakeXXF3ACore(h.core, false)
	h.core = step.Next
	if step.ZeroizeSecrets {
		h.destroyLocked()
	}
	return pqc.ErrOpenFailed
}

func openXXBlock3A(s Suite, st *transcriptState, block3A []byte, eiInCTLen int) ([]byte, error) {
	kHyb2, ivHyb2, err := st.deriveKeyIV("xx.f3a", s.ivLen())
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	defer subtleext.Clear32(&kHyb2)
	defer subtleext.ClearBytes(ivHyb2)

	pt, err := hsOpen(hsAEADInput{suite: s, key: &kHyb2, iv: ivHyb2, aad: st.h[:]}, block3A)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	if len(pt) != eiInCTLen+s.ctSize() {
		subtleext.ClearBytes(pt)
		return nil, pqc.ErrOpenFailed
	}
	if eiInCTLen > 0 {
		if _, err := decaf448.NewBasePoint(pt[:eiInCTLen]); err != nil {
			subtleext.ClearBytes(pt)
			return nil, pqc.ErrOpenFailed
		}
	}
	return pt, nil
}

// +checklocks:h.mu
func (h *Handshake) processXXBlock3BLocked(stTmp *transcriptState, block3A, b3aPT, block3B []byte) (*StaticPublicKey, []byte, error) {
	stTmp.mixHash("xx.f3a", block3A)
	peerEI := h.remoteEIBytes
	ctSR := b3aPT
	if h.suite.isCPace() {
		peerEI = b3aPT[:decaf448.ElementSize]
		ctSR = b3aPT[decaf448.ElementSize:]
	}
	if err := h.mixXXF3ServerKeysLocked(stTmp, peerEI, ctSR); err != nil {
		return nil, nil, pqc.ErrOpenFailed
	}
	peerStatic, appPayload, err := h.openXXBlock3BPayloadLocked(stTmp, block3B)
	if err != nil {
		return nil, nil, pqc.ErrOpenFailed
	}
	stTmp.mixHash("xx.f3b", block3B)
	return peerStatic, appPayload, nil
}

// +checklocks:h.mu
func (h *Handshake) mixXXF3ServerKeysLocked(stTmp *transcriptState, peerEI, ctSR []byte) error {
	dhES, err := h.localIdentity.dhStatic0(peerEI)
	if err != nil {
		return err
	}
	defer subtleext.ClearBytes(dhES)

	ssSR, err := h.decapsStaticPQ(ctSR)
	if err != nil {
		return err
	}
	defer clearByteSlices(ssSR)

	if err := stTmp.mixDH(dhES); err != nil {
		return err
	}
	if h.suite.isCPace() {
		dhEE, err := computeEphDH(h.suite, h.ephDecaf, nil, peerEI)
		if err != nil {
			return err
		}
		defer subtleext.ClearBytes(dhEE)
		if err := stTmp.mixDH(dhEE); err != nil {
			return err
		}
	}
	return mixPQSS(stTmp, ssSR)
}

// +checklocks:h.mu
func (h *Handshake) openXXBlock3BPayloadLocked(stTmp *transcriptState, block3B []byte) (*StaticPublicKey, []byte, error) {
	wantConfirmI, err := stTmp.confirmTag("i1")
	if err != nil {
		return nil, nil, pqc.ErrOpenFailed
	}
	defer subtleext.Clear32(&wantConfirmI)

	pt, err := openTranscriptBox(h.suite, stTmp, "xx.f3b", block3B)
	if err != nil {
		return nil, nil, pqc.ErrOpenFailed
	}
	defer subtleext.ClearBytes(pt)
	return h.parseXXBlock3BPlaintext(pt, &wantConfirmI)
}

func (h *Handshake) parseXXBlock3BPlaintext(pt []byte, wantConfirmI *[confirmTagSize]byte) (*StaticPublicKey, []byte, error) {
	pkSize := h.suite.spec.KEMPKSize
	if len(pt) < pkSize+confirmTagSize || !verifyConfirmTag(pt[pkSize:pkSize+confirmTagSize], wantConfirmI) {
		return nil, nil, pqc.ErrOpenFailed
	}
	peerStatic, err := h.suite.parseStaticPublicKeyRaw(pt[:pkSize])
	if err != nil {
		return nil, nil, pqc.ErrOpenFailed
	}
	if pin := h.peer.pinned; pin != nil && !peerStatic.Equal(pin) {
		return nil, nil, pqc.ErrOpenFailed
	}
	var appPayload []byte
	if tail := pt[pkSize+confirmTagSize:]; len(tail) > 0 {
		if h.peer.kind != peerAny {
			return nil, nil, pqc.ErrOpenFailed
		}
		appPayload = make([]byte, len(tail))
		copy(appPayload, tail)
	}
	return peerStatic, appPayload, nil
}

// +checklocks:h.mu
func (h *Handshake) writeXXF4Locked(dst, appPayload []byte) ([]byte, error) {
	if len(appPayload) != 0 {
		return nil, pqc.ErrInvalidInput
	}
	f4Len := h.suite.ctSize() + confirmTagSize + h.suite.hsTagSize()
	if err := checkAppendAlias(dst, f4Len, appPayload, nil); err != nil {
		return nil, err
	}
	ctSI, ssSI, err := h.encapsToStages(h.remoteStatic.stagePKs)
	if err != nil {
		return nil, h.failFatalLocked(stepHandshakeWriteCore(h.core, false))
	}
	defer clearByteSlices(ssSI)

	dhSE, err := computeEphDH(h.suite, h.ephDecaf, h.ephP521, h.remoteStatic.raw[:h.suite.pk0Size()])
	h.wipeEphemeralLocked()
	if err != nil {
		return nil, h.failFatalLocked(stepHandshakeWriteCore(h.core, false))
	}
	defer subtleext.ClearBytes(dhSE)

	f4CT, err := h.sealXXF4Locked(ctSI)
	if err != nil {
		return nil, h.failFatalLocked(stepHandshakeWriteCore(h.core, false))
	}
	h.st.mixHash("xx.f4", f4CT)
	if err := h.finalizeXXKeysLocked(dhSE, ssSI); err != nil {
		return nil, h.failFatalLocked(stepHandshakeWriteCore(h.core, false))
	}
	dst = append(dst, f4CT...)
	h.core = stepHandshakeWriteCore(h.core, true).Next
	return dst, nil
}

// +checklocks:h.mu
func (h *Handshake) sealXXF4Locked(ctSI []byte) ([]byte, error) {
	confirmR2, err := h.st.confirmTag("r2")
	if err != nil {
		return nil, err
	}
	defer subtleext.Clear32(&confirmR2)

	pt := make([]byte, 0, len(ctSI)+confirmTagSize)
	pt = append(pt, ctSI...)
	pt = append(pt, confirmR2[:]...)
	defer subtleext.ClearBytes(pt)
	return sealTranscriptBox(h.suite, &h.st, "xx.f4", pt)
}

// +checklocks:h.mu
func (h *Handshake) readXXF4Locked(flight []byte) error {
	if err := h.processXXF4Locked(flight); err != nil {
		return h.failFatalLocked(stepHandshakeXXF4Core(h.core, false))
	}
	h.core = stepHandshakeXXF4Core(h.core, true).Next
	return nil
}

// +checklocks:h.mu
func (h *Handshake) processXXF4Locked(flight []byte) error {
	ctLen := h.suite.ctSize()
	if len(flight) != ctLen+confirmTagSize+h.suite.hsTagSize() {
		return pqc.ErrOpenFailed
	}
	wantConfirmR2, err := h.st.confirmTag("r2")
	if err != nil {
		return pqc.ErrOpenFailed
	}
	defer subtleext.Clear32(&wantConfirmR2)

	pt, err := openTranscriptBox(h.suite, &h.st, "xx.f4", flight)
	if err != nil {
		return pqc.ErrOpenFailed
	}
	defer subtleext.ClearBytes(pt)

	if len(pt) != ctLen+confirmTagSize || !verifyConfirmTag(pt[ctLen:], &wantConfirmR2) {
		return pqc.ErrOpenFailed
	}
	h.st.mixHash("xx.f4", flight)

	dhSE, err := h.localIdentity.dhStatic0(h.remoteERBytes)
	if err != nil {
		return pqc.ErrOpenFailed
	}
	defer subtleext.ClearBytes(dhSE)

	ssSI, err := h.decapsStaticPQ(pt[:ctLen])
	if err != nil {
		return pqc.ErrOpenFailed
	}
	defer clearByteSlices(ssSI)

	return h.finalizeXXKeysLocked(dhSE, ssSI)
}

// +checklocks:h.mu
func (h *Handshake) finalizeXXKeysLocked(dhSE []byte, ssSI [][]byte) error {
	if err := h.st.mixDH(dhSE); err != nil {
		return err
	}
	if err := mixPQSS(&h.st, ssSI); err != nil {
		return err
	}
	sk, err := h.st.splitTransportKeys()
	if err != nil {
		sk.clear()
		return err
	}
	h.split = sk
	h.transcriptHash = h.st.h
	h.st.destroy()
	return nil
}
