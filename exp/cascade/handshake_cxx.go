package cascade

import "gosuda.org/pqc"

// ---- C-XX Flights 1..4 (Full Pure-KEM PQ Mutual Auth) ----

type cxxStageReq struct {
	flight   uint8
	dir      uint8
	ss0      []byte
	nonceLen int
}

// +checklocks:hs.mu
func (hs *Handshake) writeCXXF1Locked() ([]byte, error) {
	hdr := encodeGPCPHeader(PatternCXX, hs.suite.id, 1)
	hs.st.mixHash(hdr[:])

	ie0, err := generateClassicalEph(hs.suite.classical)
	if err != nil {
		return nil, err
	}
	hs.localEph0 = ie0
	hs.localEphPQ = make([]any, len(hs.suite.stages))

	out := make([]byte, 0, HandshakeHeaderSize+hs.suite.publicKeyRawSize())
	out = append(out, hdr[:]...)
	out = append(out, ie0.pk...)
	for i, st := range hs.suite.stages {
		pk, sk, err := st.GenerateKey()
		if err != nil {
			return nil, err
		}
		hs.localEphPQ[i] = sk
		out = append(out, pk...)
	}
	hs.st.mixHash(out[HandshakeHeaderSize:])
	hs.step = stepF1Done
	return out, nil
}

// +checklocks:hs.mu
func (hs *Handshake) readCXXF1Locked(msg []byte) ([]byte, error) {
	if err := validateGPCPHeader(msg, PatternCXX, hs.suite.id, 1); err != nil {
		return nil, err
	}
	if len(msg) != HandshakeHeaderSize+hs.suite.publicKeyRawSize() {
		return nil, pqc.ErrOpenFailed
	}
	body := msg[HandshakeHeaderSize:]
	pk0Len := hs.suite.classical.PublicKeySize()
	remEph0 := append([]byte(nil), body[:pk0Len]...)
	if err := validateClassicalPublicKey(hs.suite.classical, remEph0); err != nil {
		return nil, pqc.ErrOpenFailed
	}
	remEphPQ, err := parseCXXF1StagePKs(hs.suite.stages, body[pk0Len:])
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	st := hs.st
	st.mixHash(msg[:HandshakeHeaderSize])
	st.mixHash(body)
	hs.st = st
	hs.remoteEph0 = remEph0
	hs.remoteEphPQ = remEphPQ
	hs.step = stepF1Done
	return nil, nil
}

func parseCXXF1StagePKs(stages []StageKEM, raw []byte) ([][]byte, error) {
	remEphPQ := make([][]byte, len(stages))
	off := 0
	for i, stg := range stages {
		pk := append([]byte(nil), raw[off:off+stg.PublicKeySize]...)
		if err := stg.ValidatePublicKey(pk); err != nil {
			return nil, pqc.ErrOpenFailed
		}
		remEphPQ[i] = pk
		off += stg.PublicKeySize
	}
	return remEphPQ, nil
}

// +checklocks:hs.mu
func (hs *Handshake) writeCXXF2Locked(payload []byte) ([]byte, error) {
	nonceLen, err := aeadNonceSize(hs.suite.aead)
	if err != nil {
		return nil, err
	}
	hdr := encodeGPCPHeader(PatternCXX, hs.suite.id, 2)
	hs.st.mixHash(hdr[:])

	re0, err := generateClassicalEph(hs.suite.classical)
	if err != nil {
		return nil, err
	}
	hs.localEph0 = re0
	hs.st.mixHash(re0.pk)

	ss0, err := re0.dh(hs.suite.classical, hs.remoteEph0)
	if err != nil {
		return nil, err
	}
	defer pqc.ClearBytes(ss0)

	innerPT := make([]byte, 0, len(hs.localStatic.pub.raw)+len(payload))
	innerPT = append(innerPT, hs.localStatic.pub.raw...)
	innerPT = append(innerPT, payload...)
	defer pqc.ClearBytes(innerPT)

	req := cxxStageReq{flight: 2, dir: 1, ss0: ss0, nonceLen: nonceLen}
	env0, err := hs.sealCXXStagesLocked(req, hs.remoteEphPQ, innerPT)
	if err != nil {
		return nil, err
	}
	hs.st.mixHash(hs.localStatic.pub.raw)

	out := make([]byte, 0, HandshakeHeaderSize+len(re0.pk)+len(env0))
	out = append(out, hdr[:]...)
	out = append(out, re0.pk...)
	out = append(out, env0...)
	hs.step = stepF2Done
	return out, nil
}

// +checklocks:hs.mu
func (hs *Handshake) readCXXF2Locked(msg []byte) ([]byte, error) {
	if err := validateGPCPHeader(msg, PatternCXX, hs.suite.id, 2); err != nil {
		return nil, err
	}
	nonceLen, err := aeadNonceSize(hs.suite.aead)
	if err != nil {
		return nil, err
	}
	pk0Len := hs.suite.classical.PublicKeySize()
	if len(msg) < HandshakeHeaderSize+pk0Len {
		return nil, pqc.ErrOpenFailed
	}
	st := hs.st
	committed := false
	defer func() {
		if !committed {
			st.destroy()
		}
	}()
	st.mixHash(msg[:HandshakeHeaderSize])
	re0 := msg[HandshakeHeaderSize : HandshakeHeaderSize+pk0Len]
	env0 := msg[HandshakeHeaderSize+pk0Len:]
	st.mixHash(re0)

	ss0, err := hs.localEph0.dh(hs.suite.classical, re0)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	defer pqc.ClearBytes(ss0)

	req := cxxStageReq{flight: 2, dir: 1, ss0: ss0, nonceLen: nonceLen}
	innerPT, err := hs.openCXXStagesLocked(&st, req, hs.localEphPQ, env0)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	defer pqc.ClearBytes(innerPT)
	rsLen := hs.suite.publicKeyRawSize()
	if len(innerPT) < rsLen {
		return nil, pqc.ErrOpenFailed
	}
	remoteStatic, err := parseRawStaticPublicKey(hs.suite, innerPT[:rsLen])
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	st.mixHash(remoteStatic.raw)
	hs.st = st
	committed = true
	hs.remoteEph0 = append([]byte(nil), re0...)
	hs.remoteStatic = remoteStatic
	hs.clearLocalEphPQLocked()
	hs.step = stepF2Done
	return append([]byte(nil), innerPT[rsLen:]...), nil
}

// +checklocks:hs.mu
func (hs *Handshake) writeCXXF3Locked(payload []byte) ([]byte, error) {
	nonceLen, err := aeadNonceSize(hs.suite.aead)
	if err != nil {
		return nil, err
	}
	hdr := encodeGPCPHeader(PatternCXX, hs.suite.id, 3)
	hs.st.mixHash(hdr[:])

	hs.localEph0.destroy()
	ie2, err := generateClassicalEph(hs.suite.classical)
	if err != nil {
		return nil, err
	}
	hs.localEph0 = ie2
	hs.st.mixHash(ie2.pk)

	ss0, err := hs.dhPairEphLocked(&ie2)
	if err != nil {
		return nil, err
	}
	defer pqc.ClearBytes(ss0)

	innerPT := make([]byte, 0, len(hs.localStatic.pub.raw)+len(payload))
	innerPT = append(innerPT, hs.localStatic.pub.raw...)
	innerPT = append(innerPT, payload...)
	defer pqc.ClearBytes(innerPT)

	req := cxxStageReq{flight: 3, dir: 0, ss0: ss0, nonceLen: nonceLen}
	env0, err := hs.sealCXXStagesLocked(req, hs.remoteStatic.stagePKs, innerPT)
	if err != nil {
		return nil, err
	}
	hs.st.mixHash(hs.localStatic.pub.raw)

	out := make([]byte, 0, HandshakeHeaderSize+len(ie2.pk)+len(env0))
	out = append(out, hdr[:]...)
	out = append(out, ie2.pk...)
	out = append(out, env0...)
	hs.step = stepF3Done
	return out, nil
}

// +checklocks:hs.mu
func (hs *Handshake) readCXXF3Locked(msg []byte) ([]byte, error) {
	if err := validateGPCPHeader(msg, PatternCXX, hs.suite.id, 3); err != nil {
		return nil, err
	}
	nonceLen, err := aeadNonceSize(hs.suite.aead)
	if err != nil {
		return nil, err
	}
	pk0Len := hs.suite.classical.PublicKeySize()
	if len(msg) < HandshakeHeaderSize+pk0Len {
		return nil, pqc.ErrOpenFailed
	}
	st := hs.st
	committed := false
	defer func() {
		if !committed {
			st.destroy()
		}
	}()
	st.mixHash(msg[:HandshakeHeaderSize])
	ie2 := msg[HandshakeHeaderSize : HandshakeHeaderSize+pk0Len]
	env0 := msg[HandshakeHeaderSize+pk0Len:]
	st.mixHash(ie2)

	ss0, err := hs.dhPairLocalLocked(ie2)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	defer pqc.ClearBytes(ss0)

	req := cxxStageReq{flight: 3, dir: 0, ss0: ss0, nonceLen: nonceLen}
	innerPT, err := hs.openCXXStagesStaticLocked(&st, req, env0)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	defer pqc.ClearBytes(innerPT)
	isLen := hs.suite.publicKeyRawSize()
	if len(innerPT) < isLen {
		return nil, pqc.ErrOpenFailed
	}
	remoteStatic, err := parseRawStaticPublicKey(hs.suite, innerPT[:isLen])
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	st.mixHash(remoteStatic.raw)
	hs.st = st
	committed = true
	hs.localEph0.destroy()
	hs.remoteEph0 = append([]byte(nil), ie2...)
	hs.remoteStatic = remoteStatic
	hs.step = stepF3Done
	return append([]byte(nil), innerPT[isLen:]...), nil
}

// +checklocks:hs.mu
func (hs *Handshake) writeCXXF4Locked(payload []byte) ([]byte, error) {
	nonceLen, err := aeadNonceSize(hs.suite.aead)
	if err != nil {
		return nil, err
	}
	hdr := encodeGPCPHeader(PatternCXX, hs.suite.id, 4)
	hs.st.mixHash(hdr[:])

	re2, err := generateClassicalEph(hs.suite.classical)
	if err != nil {
		return nil, err
	}
	defer re2.destroy()
	hs.st.mixHash(re2.pk)

	ss0, err := hs.dhPairEphLocked(&re2)
	if err != nil {
		return nil, err
	}
	defer pqc.ClearBytes(ss0)

	req := cxxStageReq{flight: 4, dir: 1, ss0: ss0, nonceLen: nonceLen}
	env0, err := hs.sealCXXStagesLocked(req, hs.remoteStatic.stagePKs, payload)
	if err != nil {
		return nil, err
	}
	hs.i2r, hs.r2i = hs.st.splitTransport()
	hs.step = stepComplete

	out := make([]byte, 0, HandshakeHeaderSize+len(re2.pk)+len(env0))
	out = append(out, hdr[:]...)
	out = append(out, re2.pk...)
	out = append(out, env0...)
	return out, nil
}

// +checklocks:hs.mu
func (hs *Handshake) readCXXF4Locked(msg []byte) ([]byte, error) {
	if err := validateGPCPHeader(msg, PatternCXX, hs.suite.id, 4); err != nil {
		return nil, err
	}
	nonceLen, err := aeadNonceSize(hs.suite.aead)
	if err != nil {
		return nil, err
	}
	pk0Len := hs.suite.classical.PublicKeySize()
	if len(msg) < HandshakeHeaderSize+pk0Len {
		return nil, pqc.ErrOpenFailed
	}
	st := hs.st
	committed := false
	defer func() {
		if !committed {
			st.destroy()
		}
	}()
	st.mixHash(msg[:HandshakeHeaderSize])
	re2 := msg[HandshakeHeaderSize : HandshakeHeaderSize+pk0Len]
	env0 := msg[HandshakeHeaderSize+pk0Len:]
	st.mixHash(re2)

	ss0, err := hs.dhPairLocalLocked(re2)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	defer pqc.ClearBytes(ss0)

	req := cxxStageReq{flight: 4, dir: 1, ss0: ss0, nonceLen: nonceLen}
	pt4, err := hs.openCXXStagesStaticLocked(&st, req, env0)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	hs.st = st
	committed = true
	hs.localEph0.destroy()
	hs.clearLocalEphPQLocked()
	hs.i2r, hs.r2i = hs.st.splitTransport()
	hs.step = stepComplete
	return pt4, nil
}

// +checklocks:hs.mu
func (hs *Handshake) sealCXXStagesLocked(req cxxStageReq, targetPKs [][]byte, innerPT []byte) ([]byte, error) {
	k0 := hs.st.advanceStageKey(stageStep{algName: hs.suite.classical.String(), flight: req.flight, dir: req.dir, nonceLen: req.nonceLen}, req.ss0)
	defer k0.clear()

	ss1, ct1, err := hs.suite.stages[0].Encapsulate(targetPKs[0])
	if err != nil {
		return nil, err
	}
	defer pqc.ClearBytes(ss1)
	hs.st.mixHash(ct1)
	k1 := hs.st.advanceStageKey(stageStep{algName: hs.suite.stages[0].Name, flight: req.flight, dir: req.dir, nonceLen: req.nonceLen}, ss1)
	defer k1.clear()

	var stage1Payload []byte
	if len(hs.suite.stages) == 1 {
		stage1Payload, err = k1.seal(hs.suite.aead, innerPT)
		if err == nil {
			hs.st.mixHash(stage1Payload)
		}
	} else {
		stage1Payload, err = hs.sealCXXStage2Locked(req, &k1, targetPKs[1], innerPT)
	}
	if err != nil {
		return nil, err
	}
	inner0 := append(append([]byte(nil), ct1...), stage1Payload...)
	defer pqc.ClearBytes(inner0)
	return k0.seal(hs.suite.aead, inner0)
}

// +checklocks:hs.mu
func (hs *Handshake) sealCXXStage2Locked(req cxxStageReq, k1 *stageKey, targetPK2, innerPT []byte) ([]byte, error) {
	ss2, ct2, err := hs.suite.stages[1].Encapsulate(targetPK2)
	if err != nil {
		return nil, err
	}
	defer pqc.ClearBytes(ss2)
	hs.st.mixHash(ct2)
	k2 := hs.st.advanceStageKey(stageStep{algName: hs.suite.stages[1].Name, flight: req.flight, dir: req.dir, nonceLen: req.nonceLen}, ss2)
	defer k2.clear()

	encPT, err := k2.seal(hs.suite.aead, innerPT)
	if err != nil {
		return nil, err
	}
	hs.st.mixHash(encPT)
	inner1 := append(append([]byte(nil), ct2...), encPT...)
	defer pqc.ClearBytes(inner1)
	return k1.seal(hs.suite.aead, inner1)
}

// +checklocks:hs.mu
func (hs *Handshake) openCXXStagesLocked(st *transcriptState, req cxxStageReq, stageSKs []any, env0 []byte) ([]byte, error) {
	stages := hs.suite.stages
	return hs.openCXXStagesWithDecapLocked(st, req, env0, func(idx int, ct []byte) ([]byte, error) {
		return stages[idx].Decapsulate(stageSKs[idx], ct)
	})
}

// +checklocks:hs.mu
func (hs *Handshake) openCXXStagesStaticLocked(st *transcriptState, req cxxStageReq, env0 []byte) ([]byte, error) {
	return hs.openCXXStagesWithDecapLocked(st, req, env0, hs.localStatic.decapStage)
}

// +checklocks:hs.mu
func (hs *Handshake) openCXXStagesWithDecapLocked(st *transcriptState, req cxxStageReq, env0 []byte, decap func(int, []byte) ([]byte, error)) ([]byte, error) {
	tagSz, err := aeadTagSize(hs.suite.aead)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	k0 := st.advanceStageKey(stageStep{algName: hs.suite.classical.String(), flight: req.flight, dir: req.dir, nonceLen: req.nonceLen}, req.ss0)
	defer k0.clear()

	inner0, err := k0.open(hs.suite.aead, env0)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	defer pqc.ClearBytes(inner0)

	ct1Len := hs.suite.stages[0].CiphertextSize
	if len(inner0) < ct1Len+tagSz {
		return nil, pqc.ErrOpenFailed
	}
	ct1 := inner0[:ct1Len]
	rem1 := inner0[ct1Len:]
	st.mixHash(ct1)
	ss1, err := decap(0, ct1)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	defer pqc.ClearBytes(ss1)
	k1 := st.advanceStageKey(stageStep{algName: hs.suite.stages[0].Name, flight: req.flight, dir: req.dir, nonceLen: req.nonceLen}, ss1)
	defer k1.clear()

	if len(hs.suite.stages) == 1 {
		pt, err := k1.open(hs.suite.aead, rem1)
		if err != nil {
			return nil, pqc.ErrOpenFailed
		}
		st.mixHash(rem1)
		return pt, nil
	}
	return hs.openCXXStage2Locked(st, rem1, cxxStage2Open{req: req, k1: &k1, tagSz: tagSz, decap: decap})
}

type cxxStage2Open struct {
	req   cxxStageReq
	k1    *stageKey
	tagSz int
	decap func(int, []byte) ([]byte, error)
}

// +checklocks:hs.mu
func (hs *Handshake) openCXXStage2Locked(st *transcriptState, rem1 []byte, ctx cxxStage2Open) ([]byte, error) {
	inner1, err := ctx.k1.open(hs.suite.aead, rem1)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	defer pqc.ClearBytes(inner1)
	ct2Len := hs.suite.stages[1].CiphertextSize
	if len(inner1) < ct2Len+ctx.tagSz {
		return nil, pqc.ErrOpenFailed
	}
	ct2 := inner1[:ct2Len]
	encPT := inner1[ct2Len:]
	st.mixHash(ct2)
	ss2, err := ctx.decap(1, ct2)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	defer pqc.ClearBytes(ss2)
	k2 := st.advanceStageKey(stageStep{algName: hs.suite.stages[1].Name, flight: ctx.req.flight, dir: ctx.req.dir, nonceLen: ctx.req.nonceLen}, ss2)
	defer k2.clear()
	pt, err := k2.open(hs.suite.aead, encPT)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	st.mixHash(encPT)
	return pt, nil
}
