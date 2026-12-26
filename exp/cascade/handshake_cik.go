package cascade

import "gosuda.org/pqc"

// ---- C-IK Flight 1 (I -> R): Option A non-circular static DH ----

// +checklocks:hs.mu
func (hs *Handshake) initCIKF1EphemeralsLocked() (classicalEph, []byte, error) {
	ie0, err := generateClassicalEph(hs.suite.classical)
	if err != nil {
		return classicalEph{}, nil, err
	}
	hs.localEph0 = ie0
	hs.st.mixHash(ie0.pk)

	hs.localEphPQ = make([]any, len(hs.suite.stages))
	idBlock := make([]byte, 0, hs.suite.pqPublicKeyRawSize()+hs.suite.publicKeyRawSize())
	for i, st := range hs.suite.stages {
		pk, sk, err := st.GenerateKey()
		if err != nil {
			pqc.ClearBytes(idBlock)
			return classicalEph{}, nil, err
		}
		hs.localEphPQ[i] = sk
		idBlock = append(idBlock, pk...)
	}
	idBlock = append(idBlock, hs.localStatic.pub.raw...)
	return ie0, idBlock, nil
}

// +checklocks:hs.mu
func (hs *Handshake) sealCIKF1EnvelopeLocked(k0 *stageKey, idBlock []byte, nonceLen int) ([]byte, error) {
	ss1, ct1, err := hs.suite.stages[0].Encapsulate(hs.remoteStatic.stagePKs[0])
	if err != nil {
		return nil, err
	}
	defer pqc.ClearBytes(ss1)
	hs.st.mixHash(ct1)
	k1 := hs.st.advanceStageKey(stageStep{algName: hs.suite.stages[0].Name, flight: 1, dir: 0, nonceLen: nonceLen}, ss1)
	defer k1.clear()

	var stage1Payload []byte
	if len(hs.suite.stages) == 1 {
		stage1Payload, err = k1.seal(hs.suite.aead, idBlock)
	} else {
		stage1Payload, err = hs.sealCIKF1Stage2Locked(&k1, idBlock, nonceLen)
	}
	if err != nil {
		return nil, err
	}
	inner0 := append(append([]byte(nil), ct1...), stage1Payload...)
	defer pqc.ClearBytes(inner0)
	return k0.seal(hs.suite.aead, inner0)
}

// +checklocks:hs.mu
func (hs *Handshake) sealCIKF1Stage2Locked(k1 *stageKey, idBlock []byte, nonceLen int) ([]byte, error) {
	ss2, ct2, err := hs.suite.stages[1].Encapsulate(hs.remoteStatic.stagePKs[1])
	if err != nil {
		return nil, err
	}
	defer pqc.ClearBytes(ss2)
	hs.st.mixHash(ct2)
	k2 := hs.st.advanceStageKey(stageStep{algName: hs.suite.stages[1].Name, flight: 1, dir: 0, nonceLen: nonceLen}, ss2)
	defer k2.clear()

	encID, err := k2.seal(hs.suite.aead, idBlock)
	if err != nil {
		return nil, err
	}
	inner1 := append(append([]byte(nil), ct2...), encID...)
	defer pqc.ClearBytes(inner1)
	return k1.seal(hs.suite.aead, inner1)
}

// +checklocks:hs.mu
func (hs *Handshake) sealCIKF1PayloadLocked(idBlock, payload []byte, nonceLen int) ([]byte, error) {
	hs.st.mixHash(idBlock)
	ssStatic, err := hs.localStatic.dhClassical(hs.remoteStatic.pk0)
	if err != nil {
		return nil, err
	}
	defer pqc.ClearBytes(ssStatic)
	kp1 := hs.st.advanceStageKey(stageStep{algName: hs.suite.classical.String(), flight: 1, dir: 0, nonceLen: nonceLen}, ssStatic)
	defer kp1.clear()
	encP1, err := kp1.seal(hs.suite.aead, payload)
	if err != nil {
		return nil, err
	}
	hs.st.mixHash(encP1)
	return encP1, nil
}

// +checklocks:hs.mu
func (hs *Handshake) writeCIKF1Locked(payload []byte) ([]byte, error) {
	nonceLen, err := aeadNonceSize(hs.suite.aead)
	if err != nil {
		return nil, err
	}
	hdr := encodeGPCPHeader(PatternCIK, hs.suite.id, 1)
	hs.st.mixHash(hdr[:])

	ie0, idBlock, err := hs.initCIKF1EphemeralsLocked()
	if err != nil {
		return nil, err
	}
	defer pqc.ClearBytes(idBlock)

	ss0, err := ie0.dh(hs.suite.classical, hs.remoteStatic.pk0)
	if err != nil {
		return nil, err
	}
	defer pqc.ClearBytes(ss0)
	k0 := hs.st.advanceStageKey(stageStep{algName: hs.suite.classical.String(), flight: 1, dir: 0, nonceLen: nonceLen}, ss0)
	defer k0.clear()

	env0, err := hs.sealCIKF1EnvelopeLocked(&k0, idBlock, nonceLen)
	if err != nil {
		return nil, err
	}
	encP1, err := hs.sealCIKF1PayloadLocked(idBlock, payload, nonceLen)
	if err != nil {
		return nil, err
	}

	out := make([]byte, 0, HandshakeHeaderSize+len(ie0.pk)+len(env0)+len(encP1))
	out = append(out, hdr[:]...)
	out = append(out, ie0.pk...)
	out = append(out, env0...)
	out = append(out, encP1...)
	hs.step = stepF1Done
	return out, nil
}

func cikF1Env0Len(s Suite, idBlockLen, tagSz int) int {
	env0Len := s.stages[0].CiphertextSize + idBlockLen + 2*tagSz
	if len(s.stages) == 2 {
		env0Len += s.stages[1].CiphertextSize + tagSz
	}
	return env0Len
}

func parseCIKF1IDBlock(s Suite, idBlock []byte) ([][]byte, *StaticPublicKey, error) {
	pqOff := 0
	remEphPQ := make([][]byte, len(s.stages))
	for i, stg := range s.stages {
		cp := make([]byte, stg.PublicKeySize)
		copy(cp, idBlock[pqOff:pqOff+stg.PublicKeySize])
		if err := stg.ValidatePublicKey(cp); err != nil {
			return nil, nil, pqc.ErrOpenFailed
		}
		remEphPQ[i] = cp
		pqOff += stg.PublicKeySize
	}
	remoteStatic, err := parseRawStaticPublicKey(s, idBlock[pqOff:])
	if err != nil {
		return nil, nil, pqc.ErrOpenFailed
	}
	return remEphPQ, remoteStatic, nil
}

// +checklocks:hs.mu
func (hs *Handshake) openCIKF1Stage2Locked(st *transcriptState, rem1 []byte, k1 *stageKey, tagSz int) ([]byte, error) {
	inner1, err := k1.open(hs.suite.aead, rem1)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	defer pqc.ClearBytes(inner1)
	ct2Len := hs.suite.stages[1].CiphertextSize
	if len(inner1) < ct2Len+tagSz {
		return nil, pqc.ErrOpenFailed
	}
	ct2 := inner1[:ct2Len]
	encID := inner1[ct2Len:]
	st.mixHash(ct2)
	ss2, err := hs.localStatic.decapStage(1, ct2)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	defer pqc.ClearBytes(ss2)
	k2 := st.advanceStageKey(stageStep{algName: hs.suite.stages[1].Name, flight: 1, dir: 0, nonceLen: len(k1.nonce)}, ss2)
	defer k2.clear()
	idBlock, err := k2.open(hs.suite.aead, encID)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	return idBlock, nil
}

// +checklocks:hs.mu
func (hs *Handshake) openCIKF1IDBlockLocked(st *transcriptState, ie0, env0 []byte, tagSz int) ([]byte, error) {
	nonceLen, err := aeadNonceSize(hs.suite.aead)
	if err != nil {
		return nil, err
	}
	ss0, err := hs.localStatic.dhClassical(ie0)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	defer pqc.ClearBytes(ss0)
	k0 := st.advanceStageKey(stageStep{algName: hs.suite.classical.String(), flight: 1, dir: 0, nonceLen: nonceLen}, ss0)
	defer k0.clear()

	inner0, err := k0.open(hs.suite.aead, env0)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	defer pqc.ClearBytes(inner0)

	ct1Len := hs.suite.stages[0].CiphertextSize
	ct1 := inner0[:ct1Len]
	rem1 := inner0[ct1Len:]
	st.mixHash(ct1)
	ss1, err := hs.localStatic.decapStage(0, ct1)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	defer pqc.ClearBytes(ss1)
	k1 := st.advanceStageKey(stageStep{algName: hs.suite.stages[0].Name, flight: 1, dir: 0, nonceLen: nonceLen}, ss1)
	defer k1.clear()

	if len(hs.suite.stages) == 1 {
		idBlock, err := k1.open(hs.suite.aead, rem1)
		if err != nil {
			return nil, pqc.ErrOpenFailed
		}
		return idBlock, nil
	}
	return hs.openCIKF1Stage2Locked(st, rem1, &k1, tagSz)
}

// +checklocks:hs.mu
func (hs *Handshake) openCIKF1PayloadLocked(st *transcriptState, remotePK0, encP1 []byte, nonceLen int) ([]byte, error) {
	ssStatic, err := hs.localStatic.dhClassical(remotePK0)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	defer pqc.ClearBytes(ssStatic)
	kp1 := st.advanceStageKey(stageStep{algName: hs.suite.classical.String(), flight: 1, dir: 0, nonceLen: nonceLen}, ssStatic)
	defer kp1.clear()
	pt1, err := kp1.open(hs.suite.aead, encP1)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	st.mixHash(encP1)
	return pt1, nil
}

// +checklocks:hs.mu
func (hs *Handshake) readCIKF1Locked(msg []byte) ([]byte, error) {
	if err := validateGPCPHeader(msg, PatternCIK, hs.suite.id, 1); err != nil {
		return nil, err
	}
	nonceLen, tagSz, _, err := aeadSizes(hs.suite.aead)
	if err != nil {
		return nil, err
	}
	pk0Len := hs.suite.classical.PublicKeySize()
	idBlockLen := hs.suite.pqPublicKeyRawSize() + hs.suite.publicKeyRawSize()
	env0Len := cikF1Env0Len(hs.suite, idBlockLen, tagSz)
	if len(msg) < HandshakeHeaderSize+pk0Len+env0Len+tagSz {
		return nil, pqc.ErrOpenFailed
	}

	ie0 := msg[HandshakeHeaderSize : HandshakeHeaderSize+pk0Len]
	env0 := msg[HandshakeHeaderSize+pk0Len : HandshakeHeaderSize+pk0Len+env0Len]
	encP1 := msg[HandshakeHeaderSize+pk0Len+env0Len:]

	st := hs.st
	committed := false
	defer func() {
		if !committed {
			st.destroy()
		}
	}()
	st.mixHash(msg[:HandshakeHeaderSize])
	st.mixHash(ie0)

	idBlock, err := hs.openCIKF1IDBlockLocked(&st, ie0, env0, tagSz)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	defer pqc.ClearBytes(idBlock)
	if len(idBlock) != idBlockLen {
		return nil, pqc.ErrOpenFailed
	}

	remEphPQ, remoteStatic, err := parseCIKF1IDBlock(hs.suite, idBlock)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	st.mixHash(idBlock)
	pt1, err := hs.openCIKF1PayloadLocked(&st, remoteStatic.pk0, encP1, nonceLen)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}

	hs.st = st
	committed = true
	hs.remoteEph0 = append([]byte(nil), ie0...)
	hs.remoteEphPQ = remEphPQ
	hs.remoteStatic = remoteStatic
	hs.step = stepF1Done
	return pt1, nil
}

// ---- C-IK Flight 2 (R -> I) ----

// +checklocks:hs.mu
func (hs *Handshake) encapCIKF2PairLocked(stageIdx int) ([]byte, []byte, error) {
	stg := hs.suite.stages[stageIdx]
	ssIE, ctIE, err := stg.Encapsulate(hs.remoteEphPQ[stageIdx])
	if err != nil {
		return nil, nil, err
	}
	defer pqc.ClearBytes(ssIE)
	ssIS, ctIS, err := stg.Encapsulate(hs.remoteStatic.stagePKs[stageIdx])
	if err != nil {
		return nil, nil, err
	}
	defer pqc.ClearBytes(ssIS)
	ctPair := append(append([]byte(nil), ctIE...), ctIS...)
	ss := append(append([]byte(nil), ssIE...), ssIS...)
	return ctPair, ss, nil
}

// +checklocks:hs.mu
func (hs *Handshake) sealCIKF2Stage2Locked(k1 *stageKey, payload []byte, nonceLen int) ([]byte, error) {
	ctPair2, ss2, err := hs.encapCIKF2PairLocked(1)
	if err != nil {
		return nil, err
	}
	defer pqc.ClearBytes(ss2)
	hs.st.mixHash(ctPair2)
	k2 := hs.st.advanceStageKey(stageStep{algName: hs.suite.stages[1].Name, flight: 2, dir: 1, nonceLen: nonceLen}, ss2)
	defer k2.clear()

	encP2, err := k2.seal(hs.suite.aead, payload)
	if err != nil {
		return nil, err
	}
	hs.st.mixHash(encP2)
	inner1 := append(append([]byte(nil), ctPair2...), encP2...)
	defer pqc.ClearBytes(inner1)
	return k1.seal(hs.suite.aead, inner1)
}

// +checklocks:hs.mu
func (hs *Handshake) sealCIKF2EnvelopeLocked(k0 *stageKey, payload []byte, nonceLen int) ([]byte, error) {
	ctPair1, ss1, err := hs.encapCIKF2PairLocked(0)
	if err != nil {
		return nil, err
	}
	defer pqc.ClearBytes(ss1)
	hs.st.mixHash(ctPair1)
	k1 := hs.st.advanceStageKey(stageStep{algName: hs.suite.stages[0].Name, flight: 2, dir: 1, nonceLen: nonceLen}, ss1)
	defer k1.clear()

	var stage1Payload []byte
	if len(hs.suite.stages) == 1 {
		stage1Payload, err = k1.seal(hs.suite.aead, payload)
		if err == nil {
			hs.st.mixHash(stage1Payload)
		}
	} else {
		stage1Payload, err = hs.sealCIKF2Stage2Locked(&k1, payload, nonceLen)
	}
	if err != nil {
		return nil, err
	}
	inner0 := append(append([]byte(nil), ctPair1...), stage1Payload...)
	defer pqc.ClearBytes(inner0)
	return k0.seal(hs.suite.aead, inner0)
}

// +checklocks:hs.mu
func (hs *Handshake) writeCIKF2Locked(payload []byte) ([]byte, error) {
	nonceLen, err := aeadNonceSize(hs.suite.aead)
	if err != nil {
		return nil, err
	}
	hdr := encodeGPCPHeader(PatternCIK, hs.suite.id, 2)
	hs.st.mixHash(hdr[:])

	re0, err := generateClassicalEph(hs.suite.classical)
	if err != nil {
		return nil, err
	}
	defer re0.destroy()
	hs.st.mixHash(re0.pk)

	ss0, err := hs.dhPairEphLocked(&re0)
	if err != nil {
		return nil, err
	}
	defer pqc.ClearBytes(ss0)
	k0 := hs.st.advanceStageKey(stageStep{algName: hs.suite.classical.String(), flight: 2, dir: 1, nonceLen: nonceLen}, ss0)
	defer k0.clear()

	env0, err := hs.sealCIKF2EnvelopeLocked(&k0, payload, nonceLen)
	if err != nil {
		return nil, err
	}

	hs.i2r, hs.r2i = hs.st.splitTransport()
	hs.step = stepComplete

	out := make([]byte, 0, HandshakeHeaderSize+len(re0.pk)+len(env0))
	out = append(out, hdr[:]...)
	out = append(out, re0.pk...)
	out = append(out, env0...)
	return out, nil
}

// +checklocks:hs.mu
func (hs *Handshake) dhPairEphLocked(eph *classicalEph) ([]byte, error) {
	ssEE, err := eph.dh(hs.suite.classical, hs.remoteEph0)
	if err != nil {
		return nil, err
	}
	defer pqc.ClearBytes(ssEE)
	ssES, err := eph.dh(hs.suite.classical, hs.remoteStatic.pk0)
	if err != nil {
		return nil, err
	}
	defer pqc.ClearBytes(ssES)
	return append(append([]byte(nil), ssEE...), ssES...), nil
}

// +checklocks:hs.mu
func (hs *Handshake) dhPairLocalLocked(peerPK0 []byte) ([]byte, error) {
	ssEE, err := hs.localEph0.dh(hs.suite.classical, peerPK0)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	defer pqc.ClearBytes(ssEE)
	ssES, err := hs.localStatic.dhClassical(peerPK0)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	defer pqc.ClearBytes(ssES)
	return append(append([]byte(nil), ssEE...), ssES...), nil
}

// +checklocks:hs.mu
func (hs *Handshake) decapCIKF2PairLocked(stageIdx int, ctIE, ctIS []byte) ([]byte, error) {
	ssIE, err := hs.suite.stages[stageIdx].Decapsulate(hs.localEphPQ[stageIdx], ctIE)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	defer pqc.ClearBytes(ssIE)
	ssIS, err := hs.localStatic.decapStage(stageIdx, ctIS)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	defer pqc.ClearBytes(ssIS)
	return append(append([]byte(nil), ssIE...), ssIS...), nil
}

// +checklocks:hs.mu
func (hs *Handshake) openCIKF2Stage2Locked(st *transcriptState, rem1 []byte, k1 *stageKey, tagSz int) ([]byte, error) {
	inner1, err := k1.open(hs.suite.aead, rem1)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	defer pqc.ClearBytes(inner1)
	ct2Len := hs.suite.stages[1].CiphertextSize
	if len(inner1) < 2*ct2Len+tagSz {
		return nil, pqc.ErrOpenFailed
	}
	st.mixHash(inner1[:2*ct2Len])
	ss2, err := hs.decapCIKF2PairLocked(1, inner1[:ct2Len], inner1[ct2Len:2*ct2Len])
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	defer pqc.ClearBytes(ss2)
	k2 := st.advanceStageKey(stageStep{algName: hs.suite.stages[1].Name, flight: 2, dir: 1, nonceLen: len(k1.nonce)}, ss2)
	defer k2.clear()
	encP2 := inner1[2*ct2Len:]
	pt2, err := k2.open(hs.suite.aead, encP2)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	st.mixHash(encP2)
	return pt2, nil
}

// +checklocks:hs.mu
func (hs *Handshake) openCIKF2EnvelopeLocked(st *transcriptState, re0, env0 []byte, tagSz int) ([]byte, error) {
	nonceLen, err := aeadNonceSize(hs.suite.aead)
	if err != nil {
		return nil, err
	}
	ss0, err := hs.dhPairLocalLocked(re0)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	defer pqc.ClearBytes(ss0)
	k0 := st.advanceStageKey(stageStep{algName: hs.suite.classical.String(), flight: 2, dir: 1, nonceLen: nonceLen}, ss0)
	defer k0.clear()

	inner0, err := k0.open(hs.suite.aead, env0)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	defer pqc.ClearBytes(inner0)

	ct1Len := hs.suite.stages[0].CiphertextSize
	if len(inner0) < 2*ct1Len+tagSz {
		return nil, pqc.ErrOpenFailed
	}
	st.mixHash(inner0[:2*ct1Len])
	ss1, err := hs.decapCIKF2PairLocked(0, inner0[:ct1Len], inner0[ct1Len:2*ct1Len])
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	defer pqc.ClearBytes(ss1)
	k1 := st.advanceStageKey(stageStep{algName: hs.suite.stages[0].Name, flight: 2, dir: 1, nonceLen: nonceLen}, ss1)
	defer k1.clear()

	rem1 := inner0[2*ct1Len:]
	if len(hs.suite.stages) == 1 {
		pt2, err := k1.open(hs.suite.aead, rem1)
		if err != nil {
			return nil, pqc.ErrOpenFailed
		}
		st.mixHash(rem1)
		return pt2, nil
	}
	return hs.openCIKF2Stage2Locked(st, rem1, &k1, tagSz)
}

// +checklocks:hs.mu
func (hs *Handshake) readCIKF2Locked(msg []byte) ([]byte, error) {
	if err := validateGPCPHeader(msg, PatternCIK, hs.suite.id, 2); err != nil {
		return nil, err
	}
	_, tagSz, _, err := aeadSizes(hs.suite.aead)
	if err != nil {
		return nil, err
	}
	pk0Len := hs.suite.classical.PublicKeySize()
	if len(msg) < HandshakeHeaderSize+pk0Len+2*hs.suite.stages[0].CiphertextSize+2*tagSz {
		return nil, pqc.ErrOpenFailed
	}

	re0 := msg[HandshakeHeaderSize : HandshakeHeaderSize+pk0Len]
	env0 := msg[HandshakeHeaderSize+pk0Len:]

	st := hs.st
	committed := false
	defer func() {
		if !committed {
			st.destroy()
		}
	}()
	st.mixHash(msg[:HandshakeHeaderSize])
	st.mixHash(re0)

	pt2, err := hs.openCIKF2EnvelopeLocked(&st, re0, env0, tagSz)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	hs.st = st
	committed = true
	hs.localEph0.destroy()
	hs.clearLocalEphPQLocked()
	hs.i2r, hs.r2i = hs.st.splitTransport()
	hs.step = stepComplete
	return pt2, nil
}
