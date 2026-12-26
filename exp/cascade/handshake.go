package cascade

import (
	"sync"

	"gosuda.org/pqc"
)

const (
	stepInitReady uint8 = 1
	stepF1Done    uint8 = 2
	stepF2Done    uint8 = 3
	stepF3Done    uint8 = 4
	stepComplete  uint8 = 5
)

// Handshake executes a stateful CascadePQS C-IK (2-flight) or C-XX (4-flight) handshake.
type Handshake struct {
	mu sync.Mutex
	// +checklocks:mu
	suite Suite
	// +checklocks:mu
	pattern uint8
	// +checklocks:mu
	initiator bool
	// +checklocks:mu
	step uint8 // 0 = uninitialized zero value
	// +checklocks:mu
	destroyed bool
	// +checklocks:mu
	st transcriptState
	// +checklocks:mu
	localStatic *StaticKeyPair
	// +checklocks:mu
	remoteStatic *StaticPublicKey
	// +checklocks:mu
	localEph0 classicalEph
	// +checklocks:mu
	localEphPQ []any
	// +checklocks:mu
	remoteEph0 []byte
	// +checklocks:mu
	remoteEphPQ [][]byte
	// +checklocks:mu
	i2r [32]byte
	// +checklocks:mu
	r2i [32]byte
}

// NewInitiatorCIK initializes a 1-RTT 2-flight C-IK Initiator handshake with known remoteStatic.
func NewInitiatorCIK(s Suite, localStatic *StaticKeyPair, remoteStatic *StaticPublicKey) (*Handshake, error) {
	if !s.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	if err := localStatic.checkAlive(); err != nil {
		return nil, err
	}
	if remoteStatic == nil || !remoteStatic.suite.valid() {
		return nil, pqc.ErrInvalidKey
	}
	if localStatic.suite.id != s.id || remoteStatic.suite.id != s.id {
		return nil, pqc.ErrSuiteMismatch
	}
	prePKs := make([][]byte, 0, 1+len(s.stages))
	prePKs = append(prePKs, remoteStatic.pk0)
	prePKs = append(prePKs, remoteStatic.stagePKs...)
	return &Handshake{
		suite:        s.clone(),
		pattern:      PatternCIK,
		initiator:    true,
		step:         stepInitReady,
		st:           initTranscript(PatternCIK, uint16(s.id), s.stageNames(), prePKs...),
		localStatic:  localStatic,
		remoteStatic: remoteStatic,
	}, nil
}

// NewResponderCIK initializes a 1-RTT 2-flight C-IK Responder handshake.
func NewResponderCIK(s Suite, localStatic *StaticKeyPair) (*Handshake, error) {
	if !s.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	if err := localStatic.checkAlive(); err != nil {
		return nil, err
	}
	if localStatic.suite.id != s.id {
		return nil, pqc.ErrSuiteMismatch
	}
	prePKs := make([][]byte, 0, 1+len(s.stages))
	prePKs = append(prePKs, localStatic.pub.pk0)
	prePKs = append(prePKs, localStatic.pub.stagePKs...)
	return &Handshake{
		suite:       s.clone(),
		pattern:     PatternCIK,
		initiator:   false,
		step:        stepInitReady,
		st:          initTranscript(PatternCIK, uint16(s.id), s.stageNames(), prePKs...),
		localStatic: localStatic,
	}, nil
}

// NewInitiatorCXX initializes a 2-RTT 4-flight C-XX Initiator handshake for pure-KEM PQ mutual auth.
func NewInitiatorCXX(s Suite, localStatic *StaticKeyPair) (*Handshake, error) {
	if !s.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	if err := localStatic.checkAlive(); err != nil {
		return nil, err
	}
	if localStatic.suite.id != s.id {
		return nil, pqc.ErrSuiteMismatch
	}
	return &Handshake{
		suite:       s.clone(),
		pattern:     PatternCXX,
		initiator:   true,
		step:        stepInitReady,
		st:          initTranscript(PatternCXX, uint16(s.id), s.stageNames()),
		localStatic: localStatic,
	}, nil
}

// NewResponderCXX initializes a 2-RTT 4-flight C-XX Responder handshake for pure-KEM PQ mutual auth.
func NewResponderCXX(s Suite, localStatic *StaticKeyPair) (*Handshake, error) {
	if !s.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	if err := localStatic.checkAlive(); err != nil {
		return nil, err
	}
	if localStatic.suite.id != s.id {
		return nil, pqc.ErrSuiteMismatch
	}
	return &Handshake{
		suite:       s.clone(),
		pattern:     PatternCXX,
		initiator:   false,
		step:        stepInitReady,
		st:          initTranscript(PatternCXX, uint16(s.id), s.stageNames()),
		localStatic: localStatic,
	}, nil
}

// Finished reports whether the handshake has completed all flights and is ready for Split.
func (hs *Handshake) Finished() bool {
	if hs == nil {
		return false
	}
	hs.mu.Lock()
	defer hs.mu.Unlock()
	return !hs.destroyed && hs.step == stepComplete
}

// RemoteStaticPublicKey returns the authenticated peer StaticPublicKey once learned.
func (hs *Handshake) RemoteStaticPublicKey() *StaticPublicKey {
	if hs == nil {
		return nil
	}
	hs.mu.Lock()
	defer hs.mu.Unlock()
	if hs.destroyed {
		return nil
	}
	return hs.remoteStatic
}

// Destroy wipes all ephemeral handshake state and transport key drafts.
func (hs *Handshake) Destroy() {
	if hs == nil {
		return
	}
	hs.mu.Lock()
	defer hs.mu.Unlock()
	hs.destroyLocked()
}

// +checklocks:hs.mu
func (hs *Handshake) destroyLocked() {
	hs.st.destroy()
	hs.localEph0.destroy()
	for i, sk := range hs.localEphPQ {
		if sk != nil && i < len(hs.suite.stages) {
			hs.suite.stages[i].DestroyKey(sk)
		}
		hs.localEphPQ[i] = nil
	}
	hs.localEphPQ = nil
	pqc.ClearBytes(hs.i2r[:])
	pqc.ClearBytes(hs.r2i[:])
	hs.destroyed = true
}

// Split finalizes a completed handshake into a transport Session and wipes handshake state.
func (hs *Handshake) Split() (*Session, error) {
	if hs == nil {
		return nil, pqc.ErrInvalidKey
	}
	hs.mu.Lock()
	defer hs.mu.Unlock()
	if hs.step == 0 {
		return nil, pqc.ErrInvalidKey
	}
	if hs.destroyed {
		return nil, pqc.ErrKeyDestroyed
	}
	if hs.step != stepComplete {
		return nil, pqc.ErrInvalidInput
	}
	sess := newSession(hs.suite, hs.initiator, hs.i2r, hs.r2i)
	hs.destroyLocked()
	return sess, nil
}

// WriteMessage emits the next outbound handshake flight.
func (hs *Handshake) WriteMessage(payload []byte) ([]byte, error) {
	if hs == nil {
		return nil, pqc.ErrInvalidKey
	}
	hs.mu.Lock()
	defer hs.mu.Unlock()
	if hs.step == 0 {
		return nil, pqc.ErrInvalidKey
	}
	if hs.destroyed {
		return nil, pqc.ErrKeyDestroyed
	}
	if hs.pattern == PatternCIK {
		if hs.initiator && hs.step == stepInitReady {
			return hs.writeCIKF1Locked(payload)
		}
		if !hs.initiator && hs.step == stepF1Done {
			return hs.writeCIKF2Locked(payload)
		}
		return nil, pqc.ErrInvalidInput
	}
	if hs.pattern == PatternCXX {
		switch {
		case hs.initiator && hs.step == stepInitReady:
			if len(payload) != 0 {
				return nil, pqc.ErrInvalidInput
			}
			return hs.writeCXXF1Locked()
		case !hs.initiator && hs.step == stepF1Done:
			return hs.writeCXXF2Locked(payload)
		case hs.initiator && hs.step == stepF2Done:
			return hs.writeCXXF3Locked(payload)
		case !hs.initiator && hs.step == stepF3Done:
			return hs.writeCXXF4Locked(payload)
		default:
			return nil, pqc.ErrInvalidInput
		}
	}
	return nil, pqc.ErrInvalidKey
}

// ReadMessage processes the next inbound handshake flight and returns any decrypted flight payload.
func (hs *Handshake) ReadMessage(msg []byte) ([]byte, error) {
	if hs == nil {
		return nil, pqc.ErrInvalidKey
	}
	hs.mu.Lock()
	defer hs.mu.Unlock()
	if hs.step == 0 {
		return nil, pqc.ErrInvalidKey
	}
	if hs.destroyed {
		return nil, pqc.ErrKeyDestroyed
	}
	if hs.pattern == PatternCIK {
		if !hs.initiator && hs.step == stepInitReady {
			return hs.readCIKF1Locked(msg)
		}
		if hs.initiator && hs.step == stepF1Done {
			return hs.readCIKF2Locked(msg)
		}
		return nil, pqc.ErrInvalidInput
	}
	if hs.pattern == PatternCXX {
		switch {
		case !hs.initiator && hs.step == stepInitReady:
			return hs.readCXXF1Locked(msg)
		case hs.initiator && hs.step == stepF1Done:
			return hs.readCXXF2Locked(msg)
		case !hs.initiator && hs.step == stepF2Done:
			return hs.readCXXF3Locked(msg)
		case hs.initiator && hs.step == stepF3Done:
			return hs.readCXXF4Locked(msg)
		default:
			return nil, pqc.ErrInvalidInput
		}
	}
	return nil, pqc.ErrInvalidKey
}

// ---- C-IK Flight 1 (I -> R): Option A non-circular static DH ----

// +checklocks:hs.mu
func (hs *Handshake) writeCIKF1Locked(payload []byte) ([]byte, error) {
	nonceLen, err := aeadNonceSize(hs.suite.aead)
	if err != nil {
		return nil, err
	}
	hdr := encodeGPCPHeader(PatternCIK, hs.suite.id, 1, 0)
	hs.st.mixHash(hdr[:])

	ie0, err := generateClassicalEph(hs.suite.classical)
	if err != nil {
		return nil, err
	}
	hs.localEph0 = ie0
	hs.st.mixHash(ie0.pk)

	// Generate ephemeral PQ keypairs ie_1 [|| ie_2].
	hs.localEphPQ = make([]any, len(hs.suite.stages))
	idBlock := make([]byte, 0, hs.suite.pqPublicKeyRawSize()+hs.suite.publicKeyRawSize())
	for i, st := range hs.suite.stages {
		pk, sk, err := st.GenerateKey()
		if err != nil {
			return nil, err
		}
		hs.localEphPQ[i] = sk
		idBlock = append(idBlock, pk...)
	}
	idBlock = append(idBlock, hs.localStatic.pub.raw...)

	// Stage 0: DH(ie_0, rs_0).
	ss0, err := ie0.dh(hs.suite.classical, hs.remoteStatic.pk0)
	if err != nil {
		return nil, err
	}
	defer pqc.ClearBytes(ss0)
	aad0 := hs.st.h
	k0, n0 := hs.st.advanceStage(hs.suite.classical.String(), 1, 0, ss0, nonceLen)
	defer pqc.ClearBytes(k0[:])
	defer pqc.ClearBytes(n0)

	// Stage 1: Encap(rs_1).
	ss1, ct1, err := hs.suite.stages[0].Encapsulate(hs.remoteStatic.stagePKs[0])
	if err != nil {
		return nil, err
	}
	defer pqc.ClearBytes(ss1)
	hs.st.mixHash(ct1)
	aad1 := hs.st.h
	k1, n1 := hs.st.advanceStage(hs.suite.stages[0].Name, 1, 0, ss1, nonceLen)
	defer pqc.ClearBytes(k1[:])
	defer pqc.ClearBytes(n1)

	var env0 []byte
	if len(hs.suite.stages) == 1 {
		encID, err := aeadSeal(hs.suite.aead, &k1, n1, nil, idBlock, aad1[:])
		if err != nil {
			return nil, err
		}
		inner0 := append(append([]byte(nil), ct1...), encID...)
		env0, err = aeadSeal(hs.suite.aead, &k0, n0, nil, inner0, aad0[:])
		pqc.ClearBytes(inner0)
		if err != nil {
			return nil, err
		}
	} else {
		ss2, ct2, err := hs.suite.stages[1].Encapsulate(hs.remoteStatic.stagePKs[1])
		if err != nil {
			return nil, err
		}
		defer pqc.ClearBytes(ss2)
		hs.st.mixHash(ct2)
		aad2 := hs.st.h
		k2, n2 := hs.st.advanceStage(hs.suite.stages[1].Name, 1, 0, ss2, nonceLen)
		defer pqc.ClearBytes(k2[:])
		defer pqc.ClearBytes(n2)

		encID, err := aeadSeal(hs.suite.aead, &k2, n2, nil, idBlock, aad2[:])
		if err != nil {
			return nil, err
		}
		inner1 := append(append([]byte(nil), ct2...), encID...)
		env1, err := aeadSeal(hs.suite.aead, &k1, n1, nil, inner1, aad1[:])
		pqc.ClearBytes(inner1)
		if err != nil {
			return nil, err
		}
		inner0 := append(append([]byte(nil), ct1...), env1...)
		env0, err = aeadSeal(hs.suite.aead, &k0, n0, nil, inner0, aad0[:])
		pqc.ClearBytes(inner0)
		if err != nil {
			return nil, err
		}
	}

	// Absorb idBlock into transcript, then mix DH(is_0, rs_0) -> k_p1 for trailing payload_1.
	hs.st.mixHash(idBlock)
	ssStatic, err := hs.localStatic.dhClassical(hs.remoteStatic.pk0)
	if err != nil {
		return nil, err
	}
	defer pqc.ClearBytes(ssStatic)
	aadP1 := hs.st.h
	kp1, np1 := hs.st.advanceStage(hs.suite.classical.String(), 1, 0, ssStatic, nonceLen)
	defer pqc.ClearBytes(kp1[:])
	defer pqc.ClearBytes(np1)
	encP1, err := aeadSeal(hs.suite.aead, &kp1, np1, nil, payload, aadP1[:])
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

// +checklocks:hs.mu
func (hs *Handshake) readCIKF1Locked(msg []byte) ([]byte, error) {
	if err := validateGPCPHeader(msg, PatternCIK, hs.suite.id, 1); err != nil {
		return nil, err
	}
	nonceLen, err := aeadNonceSize(hs.suite.aead)
	if err != nil {
		return nil, err
	}
	tagSz, err := aeadTagSize(hs.suite.aead)
	if err != nil {
		return nil, err
	}
	pk0Len := hs.suite.classical.PublicKeySize()
	idBlockLen := hs.suite.pqPublicKeyRawSize() + hs.suite.publicKeyRawSize()
	env0Len := hs.suite.stages[0].CiphertextSize + idBlockLen + 2*tagSz
	if len(hs.suite.stages) == 2 {
		env0Len += hs.suite.stages[1].CiphertextSize + tagSz
	}
	if len(msg) < HandshakeHeaderSize+pk0Len+env0Len+tagSz {
		return nil, pqc.ErrOpenFailed
	}

	hdr := msg[:HandshakeHeaderSize]
	ie0 := msg[HandshakeHeaderSize : HandshakeHeaderSize+pk0Len]
	env0 := msg[HandshakeHeaderSize+pk0Len : HandshakeHeaderSize+pk0Len+env0Len]
	encP1 := msg[HandshakeHeaderSize+pk0Len+env0Len:]

	hs.st.mixHash(hdr)
	hs.st.mixHash(ie0)

	ss0, err := hs.localStatic.dhClassical(ie0)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	defer pqc.ClearBytes(ss0)
	aad0 := hs.st.h
	k0, n0 := hs.st.advanceStage(hs.suite.classical.String(), 1, 0, ss0, nonceLen)
	defer pqc.ClearBytes(k0[:])
	defer pqc.ClearBytes(n0)

	inner0, err := aeadOpen(hs.suite.aead, &k0, n0, nil, env0, aad0[:])
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	defer pqc.ClearBytes(inner0)

	ct1Len := hs.suite.stages[0].CiphertextSize
	ct1 := inner0[:ct1Len]
	rem1 := inner0[ct1Len:]
	hs.st.mixHash(ct1)
	ss1, err := hs.localStatic.decapStage(0, ct1)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	defer pqc.ClearBytes(ss1)
	aad1 := hs.st.h
	k1, n1 := hs.st.advanceStage(hs.suite.stages[0].Name, 1, 0, ss1, nonceLen)
	defer pqc.ClearBytes(k1[:])
	defer pqc.ClearBytes(n1)

	var idBlock []byte
	if len(hs.suite.stages) == 1 {
		idBlock, err = aeadOpen(hs.suite.aead, &k1, n1, nil, rem1, aad1[:])
		if err != nil {
			return nil, pqc.ErrOpenFailed
		}
	} else {
		inner1, err := aeadOpen(hs.suite.aead, &k1, n1, nil, rem1, aad1[:])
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
		hs.st.mixHash(ct2)
		ss2, err := hs.localStatic.decapStage(1, ct2)
		if err != nil {
			return nil, pqc.ErrOpenFailed
		}
		defer pqc.ClearBytes(ss2)
		aad2 := hs.st.h
		k2, n2 := hs.st.advanceStage(hs.suite.stages[1].Name, 1, 0, ss2, nonceLen)
		defer pqc.ClearBytes(k2[:])
		defer pqc.ClearBytes(n2)
		idBlock, err = aeadOpen(hs.suite.aead, &k2, n2, nil, encID, aad2[:])
		if err != nil {
			return nil, pqc.ErrOpenFailed
		}
	}
	if len(idBlock) != idBlockLen {
		return nil, pqc.ErrOpenFailed
	}

	// Parse ie_1 [|| ie_2] and remote static key is_0 || is_1 [|| is_2].
	pqOff := 0
	remEphPQ := make([][]byte, len(hs.suite.stages))
	for i, st := range hs.suite.stages {
		cp := make([]byte, st.PublicKeySize)
		copy(cp, idBlock[pqOff:pqOff+st.PublicKeySize])
		remEphPQ[i] = cp
		pqOff += st.PublicKeySize
	}
	remoteStatic, err := parseRawStaticPublicKey(hs.suite, idBlock[pqOff:])
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}

	hs.st.mixHash(idBlock)
	ssStatic, err := hs.localStatic.dhClassical(remoteStatic.pk0)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	defer pqc.ClearBytes(ssStatic)
	aadP1 := hs.st.h
	kp1, np1 := hs.st.advanceStage(hs.suite.classical.String(), 1, 0, ssStatic, nonceLen)
	defer pqc.ClearBytes(kp1[:])
	defer pqc.ClearBytes(np1)
	pt1, err := aeadOpen(hs.suite.aead, &kp1, np1, nil, encP1, aadP1[:])
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}

	hs.remoteEph0 = append([]byte(nil), ie0...)
	hs.remoteEphPQ = remEphPQ
	hs.remoteStatic = remoteStatic
	hs.step = stepF1Done
	return pt1, nil
}

// ---- C-IK Flight 2 (R -> I) ----

// +checklocks:hs.mu
func (hs *Handshake) writeCIKF2Locked(payload []byte) ([]byte, error) {
	nonceLen, err := aeadNonceSize(hs.suite.aead)
	if err != nil {
		return nil, err
	}
	hdr := encodeGPCPHeader(PatternCIK, hs.suite.id, 2, 0)
	hs.st.mixHash(hdr[:])

	re0, err := generateClassicalEph(hs.suite.classical)
	if err != nil {
		return nil, err
	}
	defer re0.destroy()
	hs.st.mixHash(re0.pk)

	ssEE, err := re0.dh(hs.suite.classical, hs.remoteEph0)
	if err != nil {
		return nil, err
	}
	defer pqc.ClearBytes(ssEE)
	ssES, err := re0.dh(hs.suite.classical, hs.remoteStatic.pk0)
	if err != nil {
		return nil, err
	}
	defer pqc.ClearBytes(ssES)
	ss0 := append(append([]byte(nil), ssEE...), ssES...)
	defer pqc.ClearBytes(ss0)

	aad0 := hs.st.h
	k0, n0 := hs.st.advanceStage(hs.suite.classical.String(), 2, 1, ss0, nonceLen)
	defer pqc.ClearBytes(k0[:])
	defer pqc.ClearBytes(n0)

	ssIE1, ctIE1, err := hs.suite.stages[0].Encapsulate(hs.remoteEphPQ[0])
	if err != nil {
		return nil, err
	}
	defer pqc.ClearBytes(ssIE1)
	ssIS1, ctIS1, err := hs.suite.stages[0].Encapsulate(hs.remoteStatic.stagePKs[0])
	if err != nil {
		return nil, err
	}
	defer pqc.ClearBytes(ssIS1)

	ctPair1 := append(append([]byte(nil), ctIE1...), ctIS1...)
	hs.st.mixHash(ctPair1)
	ss1 := append(append([]byte(nil), ssIE1...), ssIS1...)
	defer pqc.ClearBytes(ss1)
	aad1 := hs.st.h
	k1, n1 := hs.st.advanceStage(hs.suite.stages[0].Name, 2, 1, ss1, nonceLen)
	defer pqc.ClearBytes(k1[:])
	defer pqc.ClearBytes(n1)

	var env0 []byte
	if len(hs.suite.stages) == 1 {
		encP2, err := aeadSeal(hs.suite.aead, &k1, n1, nil, payload, aad1[:])
		if err != nil {
			return nil, err
		}
		inner0 := append(append([]byte(nil), ctPair1...), encP2...)
		env0, err = aeadSeal(hs.suite.aead, &k0, n0, nil, inner0, aad0[:])
		pqc.ClearBytes(inner0)
		if err != nil {
			return nil, err
		}
	} else {
		ssIE2, ctIE2, err := hs.suite.stages[1].Encapsulate(hs.remoteEphPQ[1])
		if err != nil {
			return nil, err
		}
		defer pqc.ClearBytes(ssIE2)
		ssIS2, ctIS2, err := hs.suite.stages[1].Encapsulate(hs.remoteStatic.stagePKs[1])
		if err != nil {
			return nil, err
		}
		defer pqc.ClearBytes(ssIS2)

		ctPair2 := append(append([]byte(nil), ctIE2...), ctIS2...)
		hs.st.mixHash(ctPair2)
		ss2 := append(append([]byte(nil), ssIE2...), ssIS2...)
		defer pqc.ClearBytes(ss2)
		aad2 := hs.st.h
		k2, n2 := hs.st.advanceStage(hs.suite.stages[1].Name, 2, 1, ss2, nonceLen)
		defer pqc.ClearBytes(k2[:])
		defer pqc.ClearBytes(n2)

		encP2, err := aeadSeal(hs.suite.aead, &k2, n2, nil, payload, aad2[:])
		if err != nil {
			return nil, err
		}
		inner1 := append(append([]byte(nil), ctPair2...), encP2...)
		env1, err := aeadSeal(hs.suite.aead, &k1, n1, nil, inner1, aad1[:])
		pqc.ClearBytes(inner1)
		if err != nil {
			return nil, err
		}
		inner0 := append(append([]byte(nil), ctPair1...), env1...)
		env0, err = aeadSeal(hs.suite.aead, &k0, n0, nil, inner0, aad0[:])
		pqc.ClearBytes(inner0)
		if err != nil {
			return nil, err
		}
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
func (hs *Handshake) readCIKF2Locked(msg []byte) ([]byte, error) {
	if err := validateGPCPHeader(msg, PatternCIK, hs.suite.id, 2); err != nil {
		return nil, err
	}
	nonceLen, err := aeadNonceSize(hs.suite.aead)
	if err != nil {
		return nil, err
	}
	tagSz, err := aeadTagSize(hs.suite.aead)
	if err != nil {
		return nil, err
	}
	pk0Len := hs.suite.classical.PublicKeySize()
	if len(msg) < HandshakeHeaderSize+pk0Len+2*hs.suite.stages[0].CiphertextSize+2*tagSz {
		return nil, pqc.ErrOpenFailed
	}

	hdr := msg[:HandshakeHeaderSize]
	re0 := msg[HandshakeHeaderSize : HandshakeHeaderSize+pk0Len]
	env0 := msg[HandshakeHeaderSize+pk0Len:]

	hs.st.mixHash(hdr)
	hs.st.mixHash(re0)

	ssEE, err := hs.localEph0.dh(hs.suite.classical, re0)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	defer pqc.ClearBytes(ssEE)
	ssES, err := hs.localStatic.dhClassical(re0)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	defer pqc.ClearBytes(ssES)
	ss0 := append(append([]byte(nil), ssEE...), ssES...)
	defer pqc.ClearBytes(ss0)

	aad0 := hs.st.h
	k0, n0 := hs.st.advanceStage(hs.suite.classical.String(), 2, 1, ss0, nonceLen)
	defer pqc.ClearBytes(k0[:])
	defer pqc.ClearBytes(n0)

	inner0, err := aeadOpen(hs.suite.aead, &k0, n0, nil, env0, aad0[:])
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	defer pqc.ClearBytes(inner0)

	ct1Len := hs.suite.stages[0].CiphertextSize
	if len(inner0) < 2*ct1Len+tagSz {
		return nil, pqc.ErrOpenFailed
	}
	ctIE1 := inner0[:ct1Len]
	ctIS1 := inner0[ct1Len : 2*ct1Len]
	rem1 := inner0[2*ct1Len:]
	hs.st.mixHash(inner0[:2*ct1Len])

	ssIE1, err := hs.suite.stages[0].Decapsulate(hs.localEphPQ[0], ctIE1)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	defer pqc.ClearBytes(ssIE1)
	ssIS1, err := hs.localStatic.decapStage(0, ctIS1)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	defer pqc.ClearBytes(ssIS1)

	ss1 := append(append([]byte(nil), ssIE1...), ssIS1...)
	defer pqc.ClearBytes(ss1)
	aad1 := hs.st.h
	k1, n1 := hs.st.advanceStage(hs.suite.stages[0].Name, 2, 1, ss1, nonceLen)
	defer pqc.ClearBytes(k1[:])
	defer pqc.ClearBytes(n1)

	var pt2 []byte
	if len(hs.suite.stages) == 1 {
		pt2, err = aeadOpen(hs.suite.aead, &k1, n1, nil, rem1, aad1[:])
		if err != nil {
			return nil, pqc.ErrOpenFailed
		}
	} else {
		inner1, err := aeadOpen(hs.suite.aead, &k1, n1, nil, rem1, aad1[:])
		if err != nil {
			return nil, pqc.ErrOpenFailed
		}
		defer pqc.ClearBytes(inner1)
		ct2Len := hs.suite.stages[1].CiphertextSize
		if len(inner1) < 2*ct2Len+tagSz {
			return nil, pqc.ErrOpenFailed
		}
		ctIE2 := inner1[:ct2Len]
		ctIS2 := inner1[ct2Len : 2*ct2Len]
		encP2 := inner1[2*ct2Len:]
		hs.st.mixHash(inner1[:2*ct2Len])

		ssIE2, err := hs.suite.stages[1].Decapsulate(hs.localEphPQ[1], ctIE2)
		if err != nil {
			return nil, pqc.ErrOpenFailed
		}
		defer pqc.ClearBytes(ssIE2)
		ssIS2, err := hs.localStatic.decapStage(1, ctIS2)
		if err != nil {
			return nil, pqc.ErrOpenFailed
		}
		defer pqc.ClearBytes(ssIS2)

		ss2 := append(append([]byte(nil), ssIE2...), ssIS2...)
		defer pqc.ClearBytes(ss2)
		aad2 := hs.st.h
		k2, n2 := hs.st.advanceStage(hs.suite.stages[1].Name, 2, 1, ss2, nonceLen)
		defer pqc.ClearBytes(k2[:])
		defer pqc.ClearBytes(n2)
		pt2, err = aeadOpen(hs.suite.aead, &k2, n2, nil, encP2, aad2[:])
		if err != nil {
			return nil, pqc.ErrOpenFailed
		}
	}

	hs.i2r, hs.r2i = hs.st.splitTransport()
	hs.step = stepComplete
	return pt2, nil
}

// ---- C-XX Flights 1..4 (Full Pure-KEM PQ Mutual Auth) ----

// +checklocks:hs.mu
func (hs *Handshake) writeCXXF1Locked() ([]byte, error) {
	hdr := encodeGPCPHeader(PatternCXX, hs.suite.id, 1, 0)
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
	hs.st.mixHash(msg[:HandshakeHeaderSize])
	body := msg[HandshakeHeaderSize:]
	pk0Len := hs.suite.classical.PublicKeySize()
	hs.remoteEph0 = append([]byte(nil), body[:pk0Len]...)
	hs.remoteEphPQ = make([][]byte, len(hs.suite.stages))
	off := pk0Len
	for i, st := range hs.suite.stages {
		hs.remoteEphPQ[i] = append([]byte(nil), body[off:off+st.PublicKeySize]...)
		off += st.PublicKeySize
	}
	hs.st.mixHash(body)
	hs.step = stepF1Done
	return nil, nil
}

// +checklocks:hs.mu
func (hs *Handshake) writeCXXF2Locked(payload []byte) ([]byte, error) {
	nonceLen, err := aeadNonceSize(hs.suite.aead)
	if err != nil {
		return nil, err
	}
	hdr := encodeGPCPHeader(PatternCXX, hs.suite.id, 2, 0)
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

	env0, err := hs.sealCXXStagesLocked(2, 1, ss0, hs.remoteEphPQ, innerPT, nonceLen)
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
	hs.st.mixHash(msg[:HandshakeHeaderSize])
	re0 := msg[HandshakeHeaderSize : HandshakeHeaderSize+pk0Len]
	env0 := msg[HandshakeHeaderSize+pk0Len:]
	hs.st.mixHash(re0)

	ss0, err := hs.localEph0.dh(hs.suite.classical, re0)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	defer pqc.ClearBytes(ss0)

	innerPT, err := hs.openCXXStagesLocked(2, 1, ss0, hs.localEphPQ, env0, nonceLen)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	rsLen := hs.suite.publicKeyRawSize()
	if len(innerPT) < rsLen {
		pqc.ClearBytes(innerPT)
		return nil, pqc.ErrOpenFailed
	}
	remoteStatic, err := parseRawStaticPublicKey(hs.suite, innerPT[:rsLen])
	if err != nil {
		pqc.ClearBytes(innerPT)
		return nil, pqc.ErrOpenFailed
	}
	hs.st.mixHash(remoteStatic.raw)
	hs.remoteEph0 = append([]byte(nil), re0...)
	hs.remoteStatic = remoteStatic
	hs.step = stepF2Done
	pt := append([]byte(nil), innerPT[rsLen:]...)
	pqc.ClearBytes(innerPT)
	return pt, nil
}

// +checklocks:hs.mu
func (hs *Handshake) writeCXXF3Locked(payload []byte) ([]byte, error) {
	nonceLen, err := aeadNonceSize(hs.suite.aead)
	if err != nil {
		return nil, err
	}
	hdr := encodeGPCPHeader(PatternCXX, hs.suite.id, 3, 0)
	hs.st.mixHash(hdr[:])

	hs.localEph0.destroy()
	ie2, err := generateClassicalEph(hs.suite.classical)
	if err != nil {
		return nil, err
	}
	hs.localEph0 = ie2
	hs.st.mixHash(ie2.pk)

	ssEE, err := ie2.dh(hs.suite.classical, hs.remoteEph0)
	if err != nil {
		return nil, err
	}
	defer pqc.ClearBytes(ssEE)
	ssES, err := ie2.dh(hs.suite.classical, hs.remoteStatic.pk0)
	if err != nil {
		return nil, err
	}
	defer pqc.ClearBytes(ssES)
	ss0 := append(append([]byte(nil), ssEE...), ssES...)
	defer pqc.ClearBytes(ss0)

	innerPT := make([]byte, 0, len(hs.localStatic.pub.raw)+len(payload))
	innerPT = append(innerPT, hs.localStatic.pub.raw...)
	innerPT = append(innerPT, payload...)

	env0, err := hs.sealCXXStagesLocked(3, 0, ss0, hs.remoteStatic.stagePKs, innerPT, nonceLen)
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
	hs.st.mixHash(msg[:HandshakeHeaderSize])
	ie2 := msg[HandshakeHeaderSize : HandshakeHeaderSize+pk0Len]
	env0 := msg[HandshakeHeaderSize+pk0Len:]
	hs.st.mixHash(ie2)

	ssEE, err := hs.localEph0.dh(hs.suite.classical, ie2)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	defer pqc.ClearBytes(ssEE)
	ssES, err := hs.localStatic.dhClassical(ie2)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	defer pqc.ClearBytes(ssES)
	ss0 := append(append([]byte(nil), ssEE...), ssES...)
	defer pqc.ClearBytes(ss0)

	innerPT, err := hs.openCXXStagesStaticLocked(3, 0, ss0, env0, nonceLen)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	isLen := hs.suite.publicKeyRawSize()
	if len(innerPT) < isLen {
		pqc.ClearBytes(innerPT)
		return nil, pqc.ErrOpenFailed
	}
	remoteStatic, err := parseRawStaticPublicKey(hs.suite, innerPT[:isLen])
	if err != nil {
		pqc.ClearBytes(innerPT)
		return nil, pqc.ErrOpenFailed
	}
	hs.st.mixHash(remoteStatic.raw)
	hs.remoteEph0 = append([]byte(nil), ie2...)
	hs.remoteStatic = remoteStatic
	hs.step = stepF3Done
	pt := append([]byte(nil), innerPT[isLen:]...)
	pqc.ClearBytes(innerPT)
	return pt, nil
}

// +checklocks:hs.mu
func (hs *Handshake) writeCXXF4Locked(payload []byte) ([]byte, error) {
	nonceLen, err := aeadNonceSize(hs.suite.aead)
	if err != nil {
		return nil, err
	}
	hdr := encodeGPCPHeader(PatternCXX, hs.suite.id, 4, 0)
	hs.st.mixHash(hdr[:])

	re2, err := generateClassicalEph(hs.suite.classical)
	if err != nil {
		return nil, err
	}
	defer re2.destroy()
	hs.st.mixHash(re2.pk)

	ssEE, err := re2.dh(hs.suite.classical, hs.remoteEph0)
	if err != nil {
		return nil, err
	}
	defer pqc.ClearBytes(ssEE)
	ssES, err := re2.dh(hs.suite.classical, hs.remoteStatic.pk0)
	if err != nil {
		return nil, err
	}
	defer pqc.ClearBytes(ssES)
	ss0 := append(append([]byte(nil), ssEE...), ssES...)
	defer pqc.ClearBytes(ss0)

	env0, err := hs.sealCXXStagesLocked(4, 1, ss0, hs.remoteStatic.stagePKs, payload, nonceLen)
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
	hs.st.mixHash(msg[:HandshakeHeaderSize])
	re2 := msg[HandshakeHeaderSize : HandshakeHeaderSize+pk0Len]
	env0 := msg[HandshakeHeaderSize+pk0Len:]
	hs.st.mixHash(re2)

	ssEE, err := hs.localEph0.dh(hs.suite.classical, re2)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	defer pqc.ClearBytes(ssEE)
	ssES, err := hs.localStatic.dhClassical(re2)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	defer pqc.ClearBytes(ssES)
	ss0 := append(append([]byte(nil), ssEE...), ssES...)
	defer pqc.ClearBytes(ss0)

	pt4, err := hs.openCXXStagesStaticLocked(4, 1, ss0, env0, nonceLen)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	hs.i2r, hs.r2i = hs.st.splitTransport()
	hs.step = stepComplete
	return pt4, nil
}

// +checklocks:hs.mu
func (hs *Handshake) sealCXXStagesLocked(flight, dir uint8, ss0 []byte, targetPKs [][]byte, innerPT []byte, nonceLen int) ([]byte, error) {
	aad0 := hs.st.h
	k0, n0 := hs.st.advanceStage(hs.suite.classical.String(), flight, dir, ss0, nonceLen)
	defer pqc.ClearBytes(k0[:])
	defer pqc.ClearBytes(n0)

	ss1, ct1, err := hs.suite.stages[0].Encapsulate(targetPKs[0])
	if err != nil {
		return nil, err
	}
	defer pqc.ClearBytes(ss1)
	hs.st.mixHash(ct1)
	aad1 := hs.st.h
	k1, n1 := hs.st.advanceStage(hs.suite.stages[0].Name, flight, dir, ss1, nonceLen)
	defer pqc.ClearBytes(k1[:])
	defer pqc.ClearBytes(n1)

	if len(hs.suite.stages) == 1 {
		encPT, err := aeadSeal(hs.suite.aead, &k1, n1, nil, innerPT, aad1[:])
		if err != nil {
			return nil, err
		}
		inner0 := append(append([]byte(nil), ct1...), encPT...)
		env0, err := aeadSeal(hs.suite.aead, &k0, n0, nil, inner0, aad0[:])
		pqc.ClearBytes(inner0)
		return env0, err
	}

	ss2, ct2, err := hs.suite.stages[1].Encapsulate(targetPKs[1])
	if err != nil {
		return nil, err
	}
	defer pqc.ClearBytes(ss2)
	hs.st.mixHash(ct2)
	aad2 := hs.st.h
	k2, n2 := hs.st.advanceStage(hs.suite.stages[1].Name, flight, dir, ss2, nonceLen)
	defer pqc.ClearBytes(k2[:])
	defer pqc.ClearBytes(n2)

	encPT, err := aeadSeal(hs.suite.aead, &k2, n2, nil, innerPT, aad2[:])
	if err != nil {
		return nil, err
	}
	inner1 := append(append([]byte(nil), ct2...), encPT...)
	env1, err := aeadSeal(hs.suite.aead, &k1, n1, nil, inner1, aad1[:])
	pqc.ClearBytes(inner1)
	if err != nil {
		return nil, err
	}
	inner0 := append(append([]byte(nil), ct1...), env1...)
	env0, err := aeadSeal(hs.suite.aead, &k0, n0, nil, inner0, aad0[:])
	pqc.ClearBytes(inner0)
	return env0, err
}

// +checklocks:hs.mu
func (hs *Handshake) openCXXStagesLocked(flight, dir uint8, ss0 []byte, stageSKs []any, env0 []byte, nonceLen int) ([]byte, error) {
	return hs.openCXXStagesWithDecapLocked(flight, dir, ss0, env0, nonceLen, func(idx int, ct []byte) ([]byte, error) {
		return hs.suite.stages[idx].Decapsulate(stageSKs[idx], ct)
	})
}

// +checklocks:hs.mu
func (hs *Handshake) openCXXStagesStaticLocked(flight, dir uint8, ss0 []byte, env0 []byte, nonceLen int) ([]byte, error) {
	return hs.openCXXStagesWithDecapLocked(flight, dir, ss0, env0, nonceLen, hs.localStatic.decapStage)
}

// +checklocks:hs.mu
func (hs *Handshake) openCXXStagesWithDecapLocked(flight, dir uint8, ss0, env0 []byte, nonceLen int, decap func(int, []byte) ([]byte, error)) ([]byte, error) {
	tagSz, err := aeadTagSize(hs.suite.aead)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	aad0 := hs.st.h
	k0, n0 := hs.st.advanceStage(hs.suite.classical.String(), flight, dir, ss0, nonceLen)
	defer pqc.ClearBytes(k0[:])
	defer pqc.ClearBytes(n0)

	inner0, err := aeadOpen(hs.suite.aead, &k0, n0, nil, env0, aad0[:])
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
	hs.st.mixHash(ct1)
	ss1, err := decap(0, ct1)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	defer pqc.ClearBytes(ss1)
	aad1 := hs.st.h
	k1, n1 := hs.st.advanceStage(hs.suite.stages[0].Name, flight, dir, ss1, nonceLen)
	defer pqc.ClearBytes(k1[:])
	defer pqc.ClearBytes(n1)

	if len(hs.suite.stages) == 1 {
		return aeadOpen(hs.suite.aead, &k1, n1, nil, rem1, aad1[:])
	}

	inner1, err := aeadOpen(hs.suite.aead, &k1, n1, nil, rem1, aad1[:])
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	defer pqc.ClearBytes(inner1)
	ct2Len := hs.suite.stages[1].CiphertextSize
	if len(inner1) < ct2Len+tagSz {
		return nil, pqc.ErrOpenFailed
	}
	ct2 := inner1[:ct2Len]
	encPT := inner1[ct2Len:]
	hs.st.mixHash(ct2)
	ss2, err := decap(1, ct2)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	defer pqc.ClearBytes(ss2)
	aad2 := hs.st.h
	k2, n2 := hs.st.advanceStage(hs.suite.stages[1].Name, flight, dir, ss2, nonceLen)
	defer pqc.ClearBytes(k2[:])
	defer pqc.ClearBytes(n2)
	return aeadOpen(hs.suite.aead, &k2, n2, nil, encPT, aad2[:])
}
