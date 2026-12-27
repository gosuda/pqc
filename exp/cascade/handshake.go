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

// +checklocks:hs.mu
func (hs *Handshake) checkActiveLocked() error {
	if hs.step == 0 {
		return pqc.ErrInvalidKey
	}
	if hs.destroyed {
		return pqc.ErrKeyDestroyed
	}
	return nil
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
	switch hs.pattern {
	case PatternCIK:
		return hs.writeCIKLocked(payload)
	case PatternCXX:
		return hs.writeCXXLocked(payload)
	default:
		return nil, pqc.ErrInvalidKey
	}
}

// +checklocks:hs.mu
func (hs *Handshake) writeCIKLocked(payload []byte) ([]byte, error) {
	if hs.initiator && hs.step == stepInitReady {
		return hs.writeCIKF1Locked(payload)
	}
	if !hs.initiator && hs.step == stepF1Done {
		return hs.writeCIKF2Locked(payload)
	}
	return nil, pqc.ErrInvalidInput
}

// +checklocks:hs.mu
func (hs *Handshake) writeCXXLocked(payload []byte) ([]byte, error) {
	if hs.initiator {
		if hs.step == stepInitReady {
			if len(payload) != 0 {
				return nil, pqc.ErrInvalidInput
			}
			return hs.writeCXXF1Locked()
		}
		if hs.step == stepF2Done {
			return hs.writeCXXF3Locked(payload)
		}
		return nil, pqc.ErrInvalidInput
	}
	if hs.step == stepF1Done {
		return hs.writeCXXF2Locked(payload)
	}
	if hs.step == stepF3Done {
		return hs.writeCXXF4Locked(payload)
	}
	return nil, pqc.ErrInvalidInput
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
	switch hs.pattern {
	case PatternCIK:
		return hs.readCIKLocked(msg)
	case PatternCXX:
		return hs.readCXXLocked(msg)
	default:
		return nil, pqc.ErrInvalidKey
	}
}

// +checklocks:hs.mu
func (hs *Handshake) readCIKLocked(msg []byte) ([]byte, error) {
	if !hs.initiator && hs.step == stepInitReady {
		return hs.readCIKF1Locked(msg)
	}
	if hs.initiator && hs.step == stepF1Done {
		return hs.readCIKF2Locked(msg)
	}
	return nil, pqc.ErrInvalidInput
}

// +checklocks:hs.mu
func (hs *Handshake) readCXXLocked(msg []byte) ([]byte, error) {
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
