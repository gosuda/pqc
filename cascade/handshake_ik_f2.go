package cascade

import (
	"crypto/ecdh"
	"crypto/rand"
	"math"

	"gosuda.org/pqc"
	"gosuda.org/pqc/curve/decaf448"
	"gosuda.org/pqc/internal/subtleext"
)

type ikF2Stage0 struct {
	yrWire   []byte // zeroize:public
	erWire   []byte // zeroize:public
	cpaceISK [64]byte
	dhEE     []byte
	dhSE     []byte
}

func (r *ikF2Stage0) clear() {
	subtleext.ClearBytes(r.cpaceISK[:])
	subtleext.ClearBytes(r.dhEE)
	subtleext.ClearBytes(r.dhSE)
	r.dhEE = nil
	r.dhSE = nil
}

// +checklocks:h.mu
func (h *Handshake) runIKF2ServerStage0Locked() (ikF2Stage0, error) {
	if h.suite.isCPace() {
		return h.runIKF2ServerCPaceLocked()
	}
	eR, err := ecdh.P521().GenerateKey(rand.Reader)
	if err != nil {
		return ikF2Stage0{}, err
	}
	peerEI, err := ecdh.P521().NewPublicKey(h.remoteEIBytes)
	if err != nil {
		return ikF2Stage0{}, err
	}
	dhEE, err := eR.ECDH(peerEI)
	if err != nil {
		return ikF2Stage0{}, err
	}
	dhSE, err := eR.ECDH(h.remoteStatic.p521PK)
	if err != nil {
		subtleext.ClearBytes(dhEE)
		return ikF2Stage0{}, err
	}
	return ikF2Stage0{erWire: eR.PublicKey().Bytes(), dhEE: dhEE, dhSE: dhSE}, nil
}

// +checklocks:h.mu
func (h *Handshake) runIKF2ServerCPaceLocked() (ikF2Stage0, error) {
	sid := makeCPaceSID(h.startHeader, h.context)
	g, err := decaf448.DeriveGenerator(h.kPake[:], []byte(domainPQSCPaceCI), sid)
	if err != nil {
		return ikF2Stage0{}, err
	}
	xR, err := decaf448.GenerateScalar()
	if err != nil {
		return ikF2Stage0{}, err
	}
	defer xR.Destroy()
	yR, err := g.ScalarMult(xR)
	if err != nil {
		return ikF2Stage0{}, err
	}
	zBytes, err := h.remoteYI.ScalarMult(xR)
	if err != nil {
		return ikF2Stage0{}, err
	}
	defer subtleext.Clear56(&zBytes)
	yIBytes := h.remoteYI.Bytes()
	yRBytes := yR.Bytes()
	isk := computeCPaceISK(sid, &zBytes, &yIBytes, &yRBytes)

	eR, err := decaf448.GenerateScalar()
	if err != nil {
		subtleext.ClearBytes(isk[:])
		return ikF2Stage0{}, err
	}
	defer eR.Destroy()
	erBytes := eR.BasePublicKey().Bytes()
	dhEE, err := computeEphDH(h.suite, eR, nil, h.remoteEIBytes)
	if err != nil {
		subtleext.ClearBytes(isk[:])
		return ikF2Stage0{}, err
	}
	dhSE, err := computeEphDH(h.suite, eR, nil, h.remoteStatic.raw[:decaf448.ElementSize])
	if err != nil {
		subtleext.ClearBytes(isk[:])
		subtleext.ClearBytes(dhEE)
		return ikF2Stage0{}, err
	}
	return ikF2Stage0{
		yrWire:   yRBytes[:],
		erWire:   erBytes[:],
		cpaceISK: isk,
		dhEE:     dhEE,
		dhSE:     dhSE,
	}, nil
}

// +checklocks:h.mu
func (h *Handshake) writeIKF2Locked(dst, appPayload []byte) ([]byte, error) {
	yrLen := 0
	if h.suite.isCPace() {
		yrLen = decaf448.ElementSize
	}
	fixedLen := yrLen + h.suite.pk0Size() + 2*h.suite.ctSize() + confirmTagSize + 2*h.suite.hsTagSize()
	if len(appPayload) > math.MaxInt-fixedLen {
		return nil, pqc.ErrMessageTooLarge
	}
	if err := checkAppendAlias(dst, fixedLen+len(appPayload), appPayload, nil); err != nil {
		return nil, err
	}
	ctEI, ssE, err := h.encapsToStages(h.remoteEkI)
	if err != nil {
		return nil, h.failFatalLocked(stepHandshakeWriteCore(h.core, false))
	}
	defer clearByteSlices(ssE)

	ctSI, ssSI, err := h.encapsToStages(h.remoteStatic.stagePKs)
	if err != nil {
		return nil, h.failFatalLocked(stepHandshakeWriteCore(h.core, false))
	}
	defer clearByteSlices(ssSI)

	s0, err := h.runIKF2ServerStage0Locked()
	if err != nil {
		return nil, h.failFatalLocked(stepHandshakeWriteCore(h.core, false))
	}
	defer s0.clear()

	prefix := make([]byte, 0, len(s0.yrWire)+len(s0.erWire)+len(ctEI))
	prefix = append(prefix, s0.yrWire...)
	prefix = append(prefix, s0.erWire...)
	prefix = append(prefix, ctEI...)

	h.st.mixHash("ik.f2a", prefix)
	h.st.mixHash("mode", []byte(h.modeStr))
	if err := h.mixIKF2PreKeysLocked(&s0, ssE); err != nil {
		return nil, h.failFatalLocked(stepHandshakeWriteCore(h.core, false))
	}
	outerCT, err := h.sealIKF2LayersLocked(ctSI, ssSI, appPayload)
	if err != nil {
		return nil, h.failFatalLocked(stepHandshakeWriteCore(h.core, false))
	}
	dst = growAppendBuf(dst, len(prefix)+len(outerCT))
	dst = append(dst, prefix...)
	dst = append(dst, outerCT...)
	h.core = stepHandshakeWriteCore(h.core, true).Next
	return dst, nil
}

// +checklocks:h.mu
func (h *Handshake) mixIKF2PreKeysLocked(s0 *ikF2Stage0, ssE [][]byte) error {
	if h.suite.isCPace() {
		if err := h.st.mixKey(s0.cpaceISK[:]); err != nil {
			return err
		}
	}
	if err := h.st.mixDH(s0.dhEE); err != nil {
		return err
	}
	if err := h.st.mixDH(s0.dhSE); err != nil {
		return err
	}
	if err := mixPQSS(&h.st, ssE); err != nil {
		return err
	}
	err := h.st.mixKey(h.kSym[:])
	subtleext.ClearBytes(h.kSym[:])
	subtleext.ClearBytes(h.kPake[:])
	return err
}

// +checklocks:h.mu
func (h *Handshake) sealIKF2LayersLocked(ctSI []byte, ssSI [][]byte, appPayload []byte) ([]byte, error) {
	kPre, ivPre, err := h.st.deriveKeyIV("ik.f2pre", h.suite.ivLen())
	if err != nil {
		return nil, err
	}
	defer subtleext.Clear32(&kPre)
	defer subtleext.ClearBytes(ivPre)
	aadPre := h.st.h

	if err := mixPQSS(&h.st, ssSI); err != nil {
		return nil, err
	}
	h.st.mixHash("ik.f2s", ctSI)
	confirmR, err := h.st.confirmTag("r1")
	if err != nil {
		return nil, err
	}
	defer subtleext.Clear32(&confirmR)

	innerPT := make([]byte, 0, confirmTagSize+len(appPayload))
	innerPT = append(innerPT, confirmR[:]...)
	innerPT = append(innerPT, appPayload...)
	defer subtleext.ClearBytes(innerPT)

	innerCT, err := sealTranscriptBox(h.suite, &h.st, "ik.f2post", innerPT)
	if err != nil {
		return nil, err
	}
	outerPT := make([]byte, 0, len(ctSI)+len(innerCT))
	outerPT = append(outerPT, ctSI...)
	outerPT = append(outerPT, innerCT...)
	defer subtleext.ClearBytes(outerPT)

	outerCT, err := hsSeal(hsAEADInput{suite: h.suite, key: &kPre, iv: ivPre, aad: aadPre[:]}, outerPT)
	if err != nil {
		return nil, err
	}
	h.st.mixHash("ik.f2c", outerCT)
	return outerCT, h.finalizeSplitLocked()
}

// +checklocks:h.mu
func (h *Handshake) finalizeSplitLocked() error {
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

// +checklocks:h.mu
func (h *Handshake) readIKF2Locked(flight []byte) ([]byte, error) {
	if h.core.EphemeralSKConsumed {
		return nil, h.failFatalLocked(stepHandshakeConsumeEphemeralF2Core(h.core, false))
	}
	appPayload, err := h.processIKF2Locked(flight)
	if err != nil {
		return nil, h.failFatalLocked(stepHandshakeConsumeEphemeralF2Core(h.core, false))
	}
	h.core = stepHandshakeConsumeEphemeralF2Core(h.core, true).Next
	return appPayload, nil
}

// +checklocks:h.mu
func (h *Handshake) processIKF2Locked(flight []byte) ([]byte, error) {
	yrLen := 0
	if h.suite.isCPace() {
		yrLen = decaf448.ElementSize
	}
	pk0Len := h.suite.pk0Size()
	ctLen := h.suite.ctSize()
	prefixLen := yrLen + pk0Len + ctLen
	minOuter := ctLen + confirmTagSize + 2*h.suite.hsTagSize()
	if len(flight) < prefixLen+minOuter {
		return nil, pqc.ErrOpenFailed
	}
	yrBytes := flight[:yrLen]
	erBytes := flight[yrLen : yrLen+pk0Len]
	ctEI := flight[yrLen+pk0Len : prefixLen]
	outerCT := flight[prefixLen:]

	ssE, err := h.decapsEphemeralPQLocked(ctEI)
	destroyKEMSlice(h.ephPQ)
	h.ephPQ = nil
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	defer clearByteSlices(ssE)

	s0, err := h.runIKF2ClientStage0Locked(yrBytes, erBytes)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	defer s0.clear()

	h.st.mixHash("ik.f2a", flight[:prefixLen])
	h.st.mixHash("mode", []byte(h.modeStr))
	if err := h.mixIKF2PreKeysLocked(&s0, ssE); err != nil {
		return nil, pqc.ErrOpenFailed
	}
	return h.openIKF2LayersLocked(outerCT)
}

// +checklocks:h.mu
func (h *Handshake) runIKF2ClientStage0Locked(yrBytes, erBytes []byte) (ikF2Stage0, error) {
	var res ikF2Stage0
	if h.suite.isCPace() {
		yR, err := decaf448.NewDynamicPoint(yrBytes)
		if err != nil {
			return ikF2Stage0{}, pqc.ErrOpenFailed
		}
		zBytes, err := yR.ScalarMult(h.cpaceX)
		h.cpaceX.Destroy()
		h.cpaceX = nil
		if err != nil {
			return ikF2Stage0{}, pqc.ErrOpenFailed
		}
		defer subtleext.Clear56(&zBytes)
		yRBytes := yR.Bytes()
		sid := makeCPaceSID(h.startHeader, h.context)
		res.cpaceISK = computeCPaceISK(sid, &zBytes, &h.localYI, &yRBytes)
	}
	dhEE, err := computeEphDH(h.suite, h.ephDecaf, h.ephP521, erBytes)
	if h.ephDecaf != nil {
		h.ephDecaf.Destroy()
		h.ephDecaf = nil
	}
	h.ephP521 = nil
	if err != nil {
		res.clear()
		return ikF2Stage0{}, pqc.ErrOpenFailed
	}
	dhSE, err := h.localIdentity.dhStatic0(erBytes)
	if err != nil {
		subtleext.ClearBytes(dhEE)
		res.clear()
		return ikF2Stage0{}, pqc.ErrOpenFailed
	}
	res.dhEE = dhEE
	res.dhSE = dhSE
	return res, nil
}

// +checklocks:h.mu
func (h *Handshake) openIKF2LayersLocked(outerCT []byte) ([]byte, error) {
	outerPT, err := openTranscriptBox(h.suite, &h.st, "ik.f2pre", outerCT)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	defer subtleext.ClearBytes(outerPT)

	ctLen := h.suite.ctSize()
	if len(outerPT) < ctLen+confirmTagSize+h.suite.hsTagSize() {
		return nil, pqc.ErrOpenFailed
	}
	ctSI := outerPT[:ctLen]
	innerCT := outerPT[ctLen:]

	ssSI, err := h.decapsStaticPQ(ctSI)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	defer clearByteSlices(ssSI)
	if err := mixPQSS(&h.st, ssSI); err != nil {
		return nil, pqc.ErrOpenFailed
	}
	h.st.mixHash("ik.f2s", ctSI)
	return h.openIKF2InnerLocked(innerCT, outerCT)
}

// +checklocks:h.mu
func (h *Handshake) openIKF2InnerLocked(innerCT, outerCT []byte) ([]byte, error) {
	wantConfirmR, err := h.st.confirmTag("r1")
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	defer subtleext.Clear32(&wantConfirmR)

	innerPT, err := openTranscriptBox(h.suite, &h.st, "ik.f2post", innerCT)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	defer subtleext.ClearBytes(innerPT)

	if len(innerPT) < confirmTagSize || !verifyConfirmTag(innerPT[:confirmTagSize], &wantConfirmR) {
		return nil, pqc.ErrOpenFailed
	}
	h.st.mixHash("ik.f2c", outerCT)
	if err := h.finalizeSplitLocked(); err != nil {
		return nil, pqc.ErrOpenFailed
	}
	var appPayload []byte
	if tail := innerPT[confirmTagSize:]; len(tail) > 0 {
		appPayload = make([]byte, len(tail))
		copy(appPayload, tail)
	}
	return appPayload, nil
}
