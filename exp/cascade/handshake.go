package cascade

import (
	"sync"

	"gosuda.org/pqc"
)

type stageKey struct {
	key   [32]byte
	nonce []byte
	aad   [32]byte // zeroize:public
}

func (k *stageKey) clear() {
	pqc.ClearBytes(k.key[:])
	pqc.ClearBytes(k.nonce)
}

func (k *stageKey) seal(id pqc.AEADID, pt []byte) ([]byte, error) {
	return aeadCtx{id: id, key: &k.key, nonce: k.nonce}.seal(nil, pt, k.aad[:])
}

func (k *stageKey) open(id pqc.AEADID, ct []byte) ([]byte, error) {
	return aeadCtx{id: id, key: &k.key, nonce: k.nonce}.open(nil, ct, k.aad[:])
}

type stageStep struct {
	algName  string
	flight   uint8
	dir      uint8
	nonceLen int
}

func (st *transcriptState) advanceStageKey(step stageStep, ss []byte) stageKey {
	aad := st.h
	key, nonce := st.advanceStage(step.algName, step.flight, step.dir, ss, step.nonceLen)
	return stageKey{key: key, nonce: nonce, aad: aad}
}

// Handshake executes a stateful CascadePQS C-IK (2-flight) or C-XX (4-flight) handshake.
type Handshake struct {
	mu sync.Mutex
	// +checklocks:mu
	suite Suite
	// +checklocks:mu
	core pqsHandshakeState // Pattern == 0 marks an uninitialized zero value
	// +checklocks:mu
	destroyed bool
	// +checklocks:mu
	st transcriptState
	// +checklocks:mu
	localStatic *StaticKeyPair // zeroize:borrowed
	// +checklocks:mu
	remoteStatic *StaticPublicKey // zeroize:public
	// +checklocks:mu
	localEph0 classicalEph
	// +checklocks:mu
	localEphPQ []any // zeroize:callback-destroy
	// +checklocks:mu
	remoteEph0 []byte // zeroize:public
	// +checklocks:mu
	remoteEphPQ [][]byte // zeroize:public
	// +checklocks:mu
	i2r [32]byte
	// +checklocks:mu
	r2i [32]byte
}

type handshakeInit struct {
	suite        Suite
	pattern      uint8
	initiator    bool
	localStatic  *StaticKeyPair
	remoteStatic *StaticPublicKey
	prePKs       [][]byte
}

func newHandshake(cfg handshakeInit) (*Handshake, error) {
	initStep := initHandshakeCore(cfg.pattern, cfg.initiator)
	if initStep.ErrCode != errPQSOK {
		return nil, pqc.ErrInvalidInput
	}
	return &Handshake{
		suite:        cfg.suite.clone(),
		core:         initStep.Next,
		st:           initTranscript(cfg.pattern, uint16(cfg.suite.id), cfg.suite.stageNames(), cfg.prePKs...),
		localStatic:  cfg.localStatic,
		remoteStatic: cfg.remoteStatic,
	}, nil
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
	return newHandshake(handshakeInit{
		suite: s, pattern: PatternCIK, initiator: true,
		localStatic: localStatic, remoteStatic: remoteStatic, prePKs: prePKs,
	})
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
	return newHandshake(handshakeInit{
		suite: s, pattern: PatternCIK, initiator: false,
		localStatic: localStatic, prePKs: prePKs,
	})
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
	return newHandshake(handshakeInit{
		suite: s, pattern: PatternCXX, initiator: true, localStatic: localStatic,
	})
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
	return newHandshake(handshakeInit{
		suite: s, pattern: PatternCXX, initiator: false, localStatic: localStatic,
	})
}

// Finished reports whether the handshake has completed all flights and is ready for Split.
func (hs *Handshake) Finished() bool {
	if hs == nil {
		return false
	}
	hs.mu.Lock()
	defer hs.mu.Unlock()
	return !hs.destroyed && !hs.core.Failed && hs.core.Finished && !hs.core.SplitDone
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
func (hs *Handshake) clearLocalEphPQLocked() {
	for i, sk := range hs.localEphPQ {
		if sk != nil && i < len(hs.suite.stages) {
			hs.suite.stages[i].DestroyKey(sk) // zeroize:callback-destroy
		}
		hs.localEphPQ[i] = nil
	}
	hs.localEphPQ = nil
}

// +checklocks:hs.mu
func (hs *Handshake) destroyLocked() {
	hs.st.destroy()
	hs.localEph0.destroy()
	hs.clearLocalEphPQLocked()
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
	if err := hs.checkActiveLocked(); err != nil {
		return nil, err
	}
	res, tr := stepHandshakeSplitCore(hs.core)
	hs.core = res.Next
	if res.ErrCode != errPQSOK || tr.Failed {
		if res.ZeroizeSecrets {
			hs.destroyLocked()
		}
		if res.ErrCode == errPQSNotFinished {
			return nil, pqc.ErrInvalidInput
		}
		return nil, pqc.ErrKeyDestroyed
	}
	sess := newSession(sessionInit{
		suite: hs.suite, initiator: hs.core.Initiator, i2r: hs.i2r, r2i: hs.r2i, core: tr,
	})
	if res.ZeroizeSecrets {
		hs.destroyLocked()
	}
	return sess, nil
}

// +checklocks:hs.mu
func (hs *Handshake) checkActiveLocked() error {
	if hs.core.Pattern == 0 {
		return pqc.ErrInvalidKey
	}
	if hs.destroyed || hs.core.Failed || hs.core.SplitDone {
		return pqc.ErrKeyDestroyed
	}
	return nil
}

// +checklocks:hs.mu
func (hs *Handshake) finishFlightLocked(isWrite bool, out []byte, err error) ([]byte, error) {
	res := stepHandshakeFlightCore(hs.core, isWrite, err == nil)
	hs.core = res.Next
	if res.ErrCode != errPQSOK {
		if res.ZeroizeSecrets {
			pqc.ClearBytes(out)
			if res.Next.Failed {
				hs.destroyLocked()
			}
		}
		if err != nil {
			return nil, err
		}
		return nil, pqc.ErrInvalidInput
	}
	if res.CanSplit {
		hs.i2r, hs.r2i = hs.st.splitTransport()
	}
	return out, nil
}

// WriteMessage emits the next outbound handshake flight.
func (hs *Handshake) WriteMessage(payload []byte) ([]byte, error) {
	if hs == nil {
		return nil, pqc.ErrInvalidKey
	}
	hs.mu.Lock()
	defer hs.mu.Unlock()
	if err := hs.checkActiveLocked(); err != nil {
		return nil, err
	}
	if hs.core.Finished || !isExpectedFlightDirection(hs.core.Pattern, hs.core.Initiator, hs.core.Flight, true) {
		res := stepHandshakeFlightCore(hs.core, true, false)
		hs.core = res.Next
		return nil, pqc.ErrInvalidInput
	}
	out, err := hs.dispatchWriteLocked(payload)
	if err != nil && hs.core.Pattern == PatternCXX && hs.core.Flight == 0 && len(payload) != 0 {
		return nil, err
	}
	return hs.finishFlightLocked(true, out, err)
}

// +checklocks:hs.mu
func (hs *Handshake) dispatchWriteLocked(payload []byte) ([]byte, error) {
	switch hs.core.Pattern {
	case PatternCIK:
		if hs.core.Flight == 0 {
			return hs.writeCIKF1Locked(payload)
		}
		return hs.writeCIKF2Locked(payload)
	case PatternCXX:
		return hs.dispatchWriteCXXLocked(payload)
	default:
		return nil, pqc.ErrInvalidKey
	}
}

// +checklocks:hs.mu
func (hs *Handshake) dispatchWriteCXXLocked(payload []byte) ([]byte, error) {
	switch hs.core.Flight {
	case 0:
		if len(payload) != 0 {
			return nil, pqc.ErrInvalidInput
		}
		return hs.writeCXXF1Locked()
	case 1:
		return hs.writeCXXF2Locked(payload)
	case 2:
		return hs.writeCXXF3Locked(payload)
	case 3:
		return hs.writeCXXF4Locked(payload)
	default:
		return nil, pqc.ErrInvalidInput
	}
}

// ReadMessage processes the next inbound handshake flight and returns any decrypted flight payload.
func (hs *Handshake) ReadMessage(msg []byte) ([]byte, error) {
	if hs == nil {
		return nil, pqc.ErrInvalidKey
	}
	hs.mu.Lock()
	defer hs.mu.Unlock()
	if err := hs.checkActiveLocked(); err != nil {
		return nil, err
	}
	if hs.core.Finished || !isExpectedFlightDirection(hs.core.Pattern, hs.core.Initiator, hs.core.Flight, false) {
		res := stepHandshakeFlightCore(hs.core, false, false)
		hs.core = res.Next
		return nil, pqc.ErrInvalidInput
	}
	pt, err := hs.dispatchReadLocked(msg)
	return hs.finishFlightLocked(false, pt, err)
}

// +checklocks:hs.mu
func (hs *Handshake) dispatchReadLocked(msg []byte) ([]byte, error) {
	switch hs.core.Pattern {
	case PatternCIK:
		if hs.core.Flight == 0 {
			return hs.readCIKF1Locked(msg)
		}
		return hs.readCIKF2Locked(msg)
	case PatternCXX:
		return hs.dispatchReadCXXLocked(msg)
	default:
		return nil, pqc.ErrInvalidKey
	}
}

// +checklocks:hs.mu
func (hs *Handshake) dispatchReadCXXLocked(msg []byte) ([]byte, error) {
	switch hs.core.Flight {
	case 0:
		return hs.readCXXF1Locked(msg)
	case 1:
		return hs.readCXXF2Locked(msg)
	case 2:
		return hs.readCXXF3Locked(msg)
	case 3:
		return hs.readCXXF4Locked(msg)
	default:
		return nil, pqc.ErrInvalidInput
	}
}
