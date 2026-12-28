package cascade

import (
	"crypto/ecdh"
	"crypto/rand"

	"gosuda.org/pqc"
	"gosuda.org/pqc/curve/decaf448"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/internal/wire"
)

// +checklocks:h.mu
func (h *Handshake) writeXXLocked(dst, appPayload []byte) ([]byte, error) {
	if !isExpectedFlightDirection(patternCoreXX, h.core.Initiator, h.core.Flight, true) {
		return nil, pqc.ErrInvalidInput
	}
	switch h.core.Flight {
	case 0:
		return h.writeXXF1Locked(dst, appPayload)
	case 1:
		return h.writeXXF2Locked(dst, appPayload)
	case 2:
		return h.writeXXF3Locked(dst, appPayload)
	case 3:
		return h.writeXXF4Locked(dst, appPayload)
	default:
		return nil, pqc.ErrInvalidInput
	}
}

// +checklocks:h.mu
func (h *Handshake) readXXLocked(flight []byte) ([]byte, error) {
	if !isExpectedFlightDirection(patternCoreXX, h.core.Initiator, h.core.Flight, false) {
		return nil, pqc.ErrInvalidInput
	}
	switch h.core.Flight {
	case 1:
		return nil, h.readXXF2Locked(flight)
	case 2:
		return h.readXXF3Locked(flight)
	case 3:
		return nil, h.readXXF4Locked(flight)
	default:
		return nil, pqc.ErrInvalidInput
	}
}

// +checklocks:h.mu
func (h *Handshake) writeXXF1Locked(dst, appPayload []byte) ([]byte, error) {
	if len(appPayload) != 0 {
		return nil, pqc.ErrInvalidInput
	}
	f1Len := wire.StartHeaderSize + h.suite.pk0Size() + h.suite.ekSize()
	if err := checkAppendAlias(dst, f1Len, appPayload, nil); err != nil {
		return nil, err
	}
	pub0, err := h.genClientF1Stage0Locked()
	if err != nil {
		return nil, h.failFatalLocked(stepHandshakeWriteCore(h.core, false))
	}
	dks, ekI, err := h.generateEphemeralPQ()
	if err != nil {
		return nil, h.failFatalLocked(stepHandshakeWriteCore(h.core, false))
	}
	origLen := len(dst)
	dst = growAppendBuf(dst, wire.StartHeaderSize+len(pub0)+len(ekI))
	dst = append(dst, h.startHeader[:]...)
	dst = append(dst, pub0...)
	dst = append(dst, ekI...)
	h.st.mixHash("xx.f1", dst[origLen:])
	h.ephPQ = dks
	h.core = stepHandshakeWriteCore(h.core, true).Next
	return dst, nil
}

// +checklocks:h.mu
func (h *Handshake) genClientF1Stage0Locked() ([]byte, error) {
	if h.suite.isCPace() {
		sid := makeCPaceSID(h.startHeader, h.context)
		g, err := decaf448.DeriveGenerator(h.kPake[:], []byte(domainPQSCPaceCI), sid)
		if err != nil {
			return nil, err
		}
		xI, err := decaf448.GenerateScalar()
		if err != nil {
			return nil, err
		}
		yI, err := g.ScalarMult(xI)
		if err != nil {
			xI.Destroy()
			return nil, err
		}
		h.cpaceX = xI
		h.localYI = yI.Bytes()
		return h.localYI[:], nil
	}
	eI, err := ecdh.P521().GenerateKey(rand.Reader)
	if err != nil {
		return nil, err
	}
	h.ephP521 = eI
	return eI.PublicKey().Bytes(), nil
}

// +checklocks:h.mu
func (h *Handshake) readServerXXF1Locked(flight []byte) error {
	if h.pskResolver != nil && h.requirePSK {
		return pqc.ErrOpenFailed
	}
	pk0Len := h.suite.pk0Size()
	if len(flight) != wire.StartHeaderSize+pk0Len+h.suite.ekSize() {
		return pqc.ErrOpenFailed
	}
	var sh [wire.StartHeaderSize]byte
	copy(sh[:], flight[:wire.StartHeaderSize])
	pub0 := flight[wire.StartHeaderSize : wire.StartHeaderSize+pk0Len]
	ekBytes := flight[wire.StartHeaderSize+pk0Len:]

	remoteYI, remoteEI, err := parseF1Stage0(h.suite, pub0)
	if err != nil {
		return pqc.ErrOpenFailed
	}
	eks, err := h.parseAndValidateEK(ekBytes)
	if err != nil {
		return pqc.ErrOpenFailed
	}
	stTmp, err := initTranscript(sh, h.context, nil)
	if err != nil {
		return pqc.ErrOpenFailed
	}
	stTmp.mixHash("xx.f1", flight)

	if err := h.resolveServerXXPSKLocked(); err != nil {
		stTmp.destroy()
		return pqc.ErrOpenFailed
	}
	initStep := initHandshakeCore(patternCoreXX, false)
	step := stepHandshakeReadF1Core(initStep.Next, true)
	h.patternKnown = true
	h.startHeader = sh
	h.core = step.Next
	h.st = stTmp
	h.remoteYI = remoteYI
	h.remoteEIBytes = remoteEI
	h.remoteEkI = eks
	return nil
}

// +checklocks:h.mu
func (h *Handshake) resolveServerXXPSKLocked() error {
	if h.pskResolver == nil {
		return nil
	}
	var zero32 [32]byte
	kp, ks, err := derivePSKMaterial(zero32[:])
	if err != nil {
		subtleext.ClearBytes(kp[:])
		subtleext.ClearBytes(ks[:])
		return err
	}
	h.kPake = kp
	h.kSym = ks
	h.usedPSK = false
	h.modeStr = "NOPSK"
	return nil
}

func parseF1Stage0(s Suite, pub0 []byte) (decaf448.DynamicPoint, []byte, error) {
	if s.isCPace() {
		dp, err := decaf448.NewDynamicPoint(pub0)
		if err != nil {
			return decaf448.DynamicPoint{}, nil, pqc.ErrOpenFailed
		}
		return dp, nil, nil
	}
	if _, err := ecdh.P521().NewPublicKey(pub0); err != nil {
		return decaf448.DynamicPoint{}, nil, pqc.ErrOpenFailed
	}
	cp := make([]byte, len(pub0))
	copy(cp, pub0)
	return decaf448.DynamicPoint{}, cp, nil
}

type xxF2ServerStage0 struct {
	pub0Wire []byte // zeroize:public
	erInCT   []byte // zeroize:public
	cpaceISK [64]byte
	dhEE     []byte
}

func (r *xxF2ServerStage0) clear() {
	subtleext.ClearBytes(r.cpaceISK[:])
	subtleext.ClearBytes(r.dhEE)
	r.dhEE = nil
}

// +checklocks:h.mu
func (h *Handshake) runXXF2ServerStage0Locked() (xxF2ServerStage0, error) {
	if h.suite.isCPace() {
		return h.runXXF2ServerCPaceLocked()
	}
	eR, err := ecdh.P521().GenerateKey(rand.Reader)
	if err != nil {
		return xxF2ServerStage0{}, err
	}
	peerEI, err := ecdh.P521().NewPublicKey(h.remoteEIBytes)
	if err != nil {
		return xxF2ServerStage0{}, err
	}
	dhEE, err := eR.ECDH(peerEI)
	if err != nil {
		return xxF2ServerStage0{}, err
	}
	h.ephP521 = eR
	return xxF2ServerStage0{pub0Wire: eR.PublicKey().Bytes(), dhEE: dhEE}, nil
}

// +checklocks:h.mu
func (h *Handshake) runXXF2ServerCPaceLocked() (xxF2ServerStage0, error) {
	sid := makeCPaceSID(h.startHeader, h.context)
	g, err := decaf448.DeriveGenerator(h.kPake[:], []byte(domainPQSCPaceCI), sid)
	if err != nil {
		return xxF2ServerStage0{}, err
	}
	xR, err := decaf448.GenerateScalar()
	if err != nil {
		return xxF2ServerStage0{}, err
	}
	defer xR.Destroy()
	yR, err := g.ScalarMult(xR)
	if err != nil {
		return xxF2ServerStage0{}, err
	}
	zBytes, err := h.remoteYI.ScalarMult(xR)
	if err != nil {
		return xxF2ServerStage0{}, err
	}
	defer subtleext.Clear56(&zBytes)
	yIBytes := h.remoteYI.Bytes()
	yRBytes := yR.Bytes()
	isk := computeCPaceISK(sid, &zBytes, &yIBytes, &yRBytes)

	eR, err := decaf448.GenerateScalar()
	if err != nil {
		subtleext.ClearBytes(isk[:])
		return xxF2ServerStage0{}, err
	}
	erBytes := eR.BasePublicKey().Bytes()
	h.ephDecaf = eR
	return xxF2ServerStage0{
		pub0Wire: yRBytes[:],
		erInCT:   erBytes[:],
		cpaceISK: isk,
	}, nil
}

// +checklocks:h.mu
func (h *Handshake) writeXXF2Locked(dst, appPayload []byte) ([]byte, error) {
	if len(appPayload) != 0 {
		return nil, pqc.ErrInvalidInput
	}
	erInCTLen := 0
	if h.suite.isCPace() {
		erInCTLen = decaf448.ElementSize
	}
	f2Len := h.suite.pk0Size() + h.suite.ctSize() + erInCTLen + len(h.localIdentity.pub.raw) + confirmTagSize + h.suite.hsTagSize()
	if err := checkAppendAlias(dst, f2Len, appPayload, nil); err != nil {
		return nil, err
	}
	ctEI, ssE, err := h.encapsToStages(h.remoteEkI)
	if err != nil {
		return nil, h.failFatalLocked(stepHandshakeWriteCore(h.core, false))
	}
	defer clearByteSlices(ssE)

	s0, err := h.runXXF2ServerStage0Locked()
	if err != nil {
		return nil, h.failFatalLocked(stepHandshakeWriteCore(h.core, false))
	}
	defer s0.clear()

	prefix := make([]byte, 0, len(s0.pub0Wire)+len(ctEI))
	prefix = append(prefix, s0.pub0Wire...)
	prefix = append(prefix, ctEI...)
	h.st.mixHash("xx.f2a", prefix)
	h.st.mixHash("mode", []byte(h.modeStr))

	if err := h.mixXXF2KeysLocked(&s0, ssE); err != nil {
		return nil, h.failFatalLocked(stepHandshakeWriteCore(h.core, false))
	}
	f2CT, err := h.sealXXF2PayloadLocked(s0.erInCT)
	if err != nil {
		return nil, h.failFatalLocked(stepHandshakeWriteCore(h.core, false))
	}
	h.st.mixHash("xx.f2c", f2CT)

	dst = growAppendBuf(dst, len(prefix)+len(f2CT))
	dst = append(dst, prefix...)
	dst = append(dst, f2CT...)
	h.core = stepHandshakeWriteCore(h.core, true).Next
	return dst, nil
}

// +checklocks:h.mu
func (h *Handshake) mixXXF2KeysLocked(s0 *xxF2ServerStage0, ssE [][]byte) error {
	var err error
	if h.suite.isCPace() {
		err = h.st.mixKey(s0.cpaceISK[:])
	} else {
		err = h.st.mixDH(s0.dhEE)
	}
	if err != nil {
		return err
	}
	if err := mixPQSS(&h.st, ssE); err != nil {
		return err
	}
	err = h.st.mixKey(h.kSym[:])
	subtleext.ClearBytes(h.kSym[:])
	subtleext.ClearBytes(h.kPake[:])
	return err
}

// +checklocks:h.mu
func (h *Handshake) sealXXF2PayloadLocked(erInCT []byte) ([]byte, error) {
	kHyb1, ivHyb1, err := h.st.deriveKeyIV("xx.f2", h.suite.ivLen())
	if err != nil {
		return nil, err
	}
	defer subtleext.Clear32(&kHyb1)
	defer subtleext.ClearBytes(ivHyb1)

	confirmR, err := h.st.confirmTag("r1")
	if err != nil {
		return nil, err
	}
	defer subtleext.Clear32(&confirmR)

	pt := make([]byte, 0, len(erInCT)+len(h.localIdentity.pub.raw)+confirmTagSize)
	pt = append(pt, erInCT...)
	pt = append(pt, h.localIdentity.pub.raw...)
	pt = append(pt, confirmR[:]...)
	defer subtleext.ClearBytes(pt)
	return hsSeal(hsAEADInput{suite: h.suite, key: &kHyb1, iv: ivHyb1, aad: h.st.h[:]}, pt)
}

// +checklocks:h.mu
func (h *Handshake) readXXF2Locked(flight []byte) error {
	if h.core.EphemeralSKConsumed {
		return h.failFatalLocked(stepHandshakeConsumeEphemeralF2Core(h.core, false))
	}
	if err := h.processXXF2Locked(flight); err != nil {
		return h.failFatalLocked(stepHandshakeConsumeEphemeralF2Core(h.core, false))
	}
	h.core = stepHandshakeConsumeEphemeralF2Core(h.core, true).Next
	return nil
}

// +checklocks:h.mu
func (h *Handshake) processXXF2Locked(flight []byte) error {
	pk0Len := h.suite.pk0Size()
	ctLen := h.suite.ctSize()
	erInCTLen := 0
	if h.suite.isCPace() {
		erInCTLen = decaf448.ElementSize
	}
	wantCTLen := erInCTLen + h.suite.spec.KEMPKSize + confirmTagSize + h.suite.hsTagSize()
	if len(flight) != pk0Len+ctLen+wantCTLen {
		return pqc.ErrOpenFailed
	}
	pub0 := flight[:pk0Len]
	ctEI := flight[pk0Len : pk0Len+ctLen]
	f2CT := flight[pk0Len+ctLen:]

	ssE, err := h.decapsEphemeralPQLocked(ctEI)
	destroyKEMSlice(h.ephPQ)
	h.ephPQ = nil
	if err != nil {
		return pqc.ErrOpenFailed
	}
	defer clearByteSlices(ssE)

	s0, err := h.runXXF2ClientStage0Locked(pub0)
	if err != nil {
		return pqc.ErrOpenFailed
	}
	defer s0.clear()

	h.st.mixHash("xx.f2a", flight[:pk0Len+ctLen])
	h.st.mixHash("mode", []byte(h.modeStr))
	if err := h.mixXXF2KeysLocked(&s0, ssE); err != nil {
		return pqc.ErrOpenFailed
	}
	return h.openAndVerifyXXF2CTLocked(f2CT, pub0, erInCTLen)
}

// +checklocks:h.mu
func (h *Handshake) runXXF2ClientStage0Locked(pub0 []byte) (xxF2ServerStage0, error) {
	if h.suite.isCPace() {
		yR, err := decaf448.NewDynamicPoint(pub0)
		if err != nil {
			return xxF2ServerStage0{}, pqc.ErrOpenFailed
		}
		zBytes, err := yR.ScalarMult(h.cpaceX)
		h.cpaceX.Destroy()
		h.cpaceX = nil
		if err != nil {
			return xxF2ServerStage0{}, pqc.ErrOpenFailed
		}
		defer subtleext.Clear56(&zBytes)
		yRBytes := yR.Bytes()
		sid := makeCPaceSID(h.startHeader, h.context)
		isk := computeCPaceISK(sid, &zBytes, &h.localYI, &yRBytes)
		return xxF2ServerStage0{cpaceISK: isk}, nil
	}
	peerER, err := ecdh.P521().NewPublicKey(pub0)
	if err != nil {
		return xxF2ServerStage0{}, pqc.ErrOpenFailed
	}
	dhEE, err := h.ephP521.ECDH(peerER)
	if err != nil {
		return xxF2ServerStage0{}, pqc.ErrOpenFailed
	}
	return xxF2ServerStage0{dhEE: dhEE}, nil
}

// +checklocks:h.mu
func (h *Handshake) openAndVerifyXXF2CTLocked(f2CT, pub0 []byte, erInCTLen int) error {
	kHyb1, ivHyb1, err := h.st.deriveKeyIV("xx.f2", h.suite.ivLen())
	if err != nil {
		return pqc.ErrOpenFailed
	}
	defer subtleext.Clear32(&kHyb1)
	defer subtleext.ClearBytes(ivHyb1)

	wantConfirmR, err := h.st.confirmTag("r1")
	if err != nil {
		return pqc.ErrOpenFailed
	}
	defer subtleext.Clear32(&wantConfirmR)

	pt, err := hsOpen(hsAEADInput{suite: h.suite, key: &kHyb1, iv: ivHyb1, aad: h.st.h[:]}, f2CT)
	if err != nil {
		return pqc.ErrOpenFailed
	}
	defer subtleext.ClearBytes(pt)

	if len(pt) != erInCTLen+h.suite.spec.KEMPKSize+confirmTagSize {
		return pqc.ErrOpenFailed
	}
	if !verifyConfirmTag(pt[len(pt)-confirmTagSize:], &wantConfirmR) {
		return pqc.ErrOpenFailed
	}
	erBytes := pub0
	if erInCTLen > 0 {
		if _, err := decaf448.NewBasePoint(pt[:erInCTLen]); err != nil {
			return pqc.ErrOpenFailed
		}
		erBytes = pt[:erInCTLen]
	}
	peerStatic, err := h.suite.parseStaticPublicKeyRaw(pt[erInCTLen : erInCTLen+h.suite.spec.KEMPKSize])
	if err != nil {
		return pqc.ErrOpenFailed
	}
	h.st.mixHash("xx.f2c", f2CT)
	h.remoteStatic = peerStatic
	h.remoteERBytes = append([]byte(nil), erBytes...)
	return nil
}

func verifyConfirmTag(gotSlice []byte, want *[confirmTagSize]byte) bool {
	if len(gotSlice) != confirmTagSize {
		return false
	}
	var got [confirmTagSize]byte
	copy(got[:], gotSlice)
	eq := subtleext.Equal32(&got, want)
	subtleext.Clear32(&got)
	return eq == 1
}
