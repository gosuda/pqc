package session

import (
	"encoding/binary"
	"sync"

	"gosuda.org/pqc"
)

// HandshakeConfig configures a PQIK or PQXX PQNoise handshake.
type HandshakeConfig struct {
	Suite        Suite
	Pattern      Pattern
	Initiator    bool
	LocalStatic  *StaticKeyPair
	RemoteStatic *StaticPublicKey // Required for PQIK initiator; optional static-key pin for PQIK responder and PQXX.
	Prologue     []byte
	Ratchet      *RatchetConfig
}

// Handshake manages a single PQIK or PQXX handshake until Finish produces a Session.
type Handshake struct {
	mu sync.Mutex
	// +checklocks:mu
	destroyed bool
	// +checklocks:mu
	failed bool
	// +checklocks:mu
	done bool

	// +checklocks:mu
	suite Suite
	// +checklocks:mu
	pattern   Pattern
	initiator bool
	// +checklocks:mu
	ratchet RatchetConfig
	// +checklocks:mu
	localSK *StaticKeyPair

	// +checklocks:mu
	remotePK *StaticPublicKey
	// +checklocks:mu
	expectedRemotePK *StaticPublicKey
	// +checklocks:mu
	ephSK kemPrivateKey
	// +checklocks:mu
	remoteEphPK kemPublicKey
	// +checklocks:mu
	sym symmetricState
	// +checklocks:mu
	step uint8
}

// NewHandshake initializes a PQIK or PQXX handshake state machine.
func NewHandshake(cfg HandshakeConfig) (*Handshake, error) {
	rc, err := validateHandshakeConfig(cfg)
	if err != nil {
		return nil, err
	}
	sym, err := initSymmetricState(cfg.Pattern, cfg.Suite, cfg.Prologue)
	if err != nil {
		return nil, err
	}
	hs := &Handshake{
		suite:     cfg.Suite,
		pattern:   cfg.Pattern,
		initiator: cfg.Initiator,
		ratchet:   rc,
		localSK:   cfg.LocalStatic,
		sym:       sym,
		step:      1,
	}
	if cfg.Pattern == PatternPQIK && cfg.Initiator {
		hs.remotePK = cfg.RemoteStatic
		hs.sym.mixHash(cfg.RemoteStatic.enc)
	} else {
		hs.expectedRemotePK = cfg.RemoteStatic
		if cfg.Pattern == PatternPQIK {
			hs.sym.mixHash(cfg.LocalStatic.PublicKey().enc)
		}
	}
	return hs, nil
}

func validateHandshakeConfig(cfg HandshakeConfig) (RatchetConfig, error) {
	if _, ok := cfg.Pattern.name(); !ok || !cfg.Suite.valid() {
		return RatchetConfig{}, pqc.ErrUnsupportedSuite
	}
	if err := cfg.LocalStatic.checkAlive(); err != nil {
		return RatchetConfig{}, err
	}
	if cfg.LocalStatic.suite.id != cfg.Suite.id {
		return RatchetConfig{}, pqc.ErrSuiteMismatch
	}
	if err := validateRemoteStatic(cfg); err != nil {
		return RatchetConfig{}, err
	}
	return resolveRatchetConfig(cfg.Ratchet)
}

func validateRemoteStatic(cfg HandshakeConfig) error {
	if cfg.RemoteStatic == nil {
		if cfg.Pattern == PatternPQIK && cfg.Initiator {
			return pqc.ErrInvalidKey
		}
		return nil
	}
	if !cfg.RemoteStatic.suite.valid() || cfg.RemoteStatic.raw == nil {
		return pqc.ErrInvalidKey
	}
	if cfg.RemoteStatic.suite.id != cfg.Suite.id {
		return pqc.ErrSuiteMismatch
	}
	return nil
}

// +checklocks:hs.mu
func (hs *Handshake) totalStepsLocked() uint8 {
	if hs.pattern == PatternPQIK {
		return 2
	}
	return 4
}

func (hs *Handshake) expectsWrite(step uint8) bool {
	if hs.initiator {
		return step%2 == 1
	}
	return step%2 == 0
}

// WriteMessage generates the next outbound handshake flight carrying optional payload.
func (hs *Handshake) WriteMessage(payload []byte) ([]byte, error) {
	if hs == nil {
		return nil, pqc.ErrInvalidInput
	}
	hs.mu.Lock()
	defer hs.mu.Unlock()
	if err := hs.checkReadyLocked(true); err != nil {
		return nil, err
	}
	if len(payload) > maxHandshakePayload {
		return nil, pqc.ErrMessageTooLarge
	}
	body, err := hs.buildFlightLocked(payload)
	if err != nil {
		hs.abortLocked()
		return nil, err
	}
	frame := hs.packHandshakeFrameLocked(hs.step, body)
	hs.advanceStepLocked()
	return frame, nil
}

// ReadMessage verifies and processes an inbound handshake flight, returning its decrypted payload.
func (hs *Handshake) ReadMessage(frame []byte) ([]byte, error) {
	if hs == nil {
		return nil, pqc.ErrInvalidInput
	}
	hs.mu.Lock()
	defer hs.mu.Unlock()
	if err := hs.checkReadyLocked(false); err != nil {
		return nil, err
	}
	body, err := hs.unpackHandshakeFrameLocked(frame)
	if err != nil {
		hs.abortLocked()
		return nil, err
	}
	pt, err := hs.consumeFlightLocked(body)
	if err != nil {
		hs.abortLocked()
		return nil, err
	}
	hs.advanceStepLocked()
	return pt, nil
}

// +checklocks:hs.mu
func (hs *Handshake) checkReadyLocked(writing bool) error {
	if hs.destroyed {
		return pqc.ErrKeyDestroyed
	}
	if hs.failed || hs.done {
		return pqc.ErrInvalidInput
	}
	if hs.expectsWrite(hs.step) != writing {
		return pqc.ErrInvalidInput
	}
	return nil
}

// +checklocks:hs.mu
func (hs *Handshake) advanceStepLocked() {
	if hs.step >= hs.totalStepsLocked() {
		hs.done = true
		if hs.ephSK != nil {
			hs.ephSK.destroy()
			hs.ephSK = nil
		}
		return
	}
	hs.step++
}

// +checklocks:hs.mu
func (hs *Handshake) packHandshakeFrameLocked(step uint8, body []byte) []byte {
	fh := encodeFixedHeader(hs.suite.id)
	out := make([]byte, handshakeHdrSize+len(body))
	copy(out[:fixedHeaderSize], fh[:])
	out[9] = byte(hs.pattern)
	out[10] = step
	binary.BigEndian.PutUint32(out[11:15], uint32(len(body))) //nolint:gosec // bounded by KEM sizes + maxHandshakePayload
	copy(out[handshakeHdrSize:], body)
	return out
}

// +checklocks:hs.mu
func (hs *Handshake) flightBodyOverheadLocked() int {
	pkSz, ctSz := hs.suite.kem.pkSize(), hs.suite.kem.ctSize()
	if hs.pattern == PatternPQIK {
		if hs.step == 1 {
			return 2*pkSz + ctSz + 2*totalTagLen
		}
		return 2*ctSz + totalTagLen
	}
	switch hs.step {
	case 1:
		return pkSz
	case 2, 3:
		return ctSz + pkSz + 2*totalTagLen
	default:
		return ctSz + totalTagLen
	}
}

// +checklocks:hs.mu
func (hs *Handshake) unpackHandshakeFrameLocked(frame []byte) ([]byte, error) {
	if len(frame) < handshakeHdrSize {
		return nil, pqc.ErrOpenFailed
	}
	if err := verifyFixedHeader(frame[:fixedHeaderSize], hs.suite.id); err != nil {
		return nil, err
	}
	if Pattern(frame[9]) != hs.pattern || frame[10] != hs.step {
		return nil, pqc.ErrOpenFailed
	}
	bodyLen := binary.BigEndian.Uint32(frame[11:15])
	body := frame[handshakeHdrSize:]
	maxBody := hs.flightBodyOverheadLocked() + maxHandshakePayload
	if len(body) > maxBody || uint64(len(body)) != uint64(bodyLen) {
		return nil, pqc.ErrOpenFailed
	}
	return body, nil
}

// +checklocks:hs.mu
func (hs *Handshake) buildFlightLocked(payload []byte) ([]byte, error) {
	if hs.pattern == PatternPQIK {
		if hs.step == 1 {
			return hs.writePQIK1Locked(payload)
		}
		return hs.writePQIK2Locked(payload)
	}
	switch hs.step {
	case 1:
		return hs.writePQXX1Locked(payload)
	case 2:
		return hs.writePQXX2Locked(payload)
	case 3:
		return hs.writePQXX3Locked(payload)
	case 4:
		return hs.writePQXX4Locked(payload)
	default:
		return nil, pqc.ErrInvalidInput
	}
}

// +checklocks:hs.mu
func (hs *Handshake) consumeFlightLocked(body []byte) ([]byte, error) {
	if hs.pattern == PatternPQIK {
		if hs.step == 1 {
			return hs.readPQIK1Locked(body)
		}
		return hs.readPQIK2Locked(body)
	}
	switch hs.step {
	case 1:
		return hs.readPQXX1Locked(body)
	case 2:
		return hs.readPQXX2Locked(body)
	case 3:
		return hs.readPQXX3Locked(body)
	case 4:
		return hs.readPQXX4Locked(body)
	default:
		return nil, pqc.ErrOpenFailed
	}
}

// +checklocks:hs.mu
func (hs *Handshake) writePQIK1Locked(payload []byte) ([]byte, error) {
	ephSK, err := hs.suite.kem.generate()
	if err != nil {
		return nil, err
	}
	hs.ephSK = ephSK
	ephPK := ephSK.public().bytes()
	hs.sym.mixHash(ephPK)

	ssRS, ctRS := hs.remotePK.raw.encapsulate()
	defer clearBytes(ssRS)
	hs.sym.mixHash(ctRS)
	hs.sym.mixKey(ssRS)

	encS, err := hs.sym.encryptAndHash(hs.localSK.PublicKey().enc)
	if err != nil {
		return nil, err
	}
	encP1, err := hs.sym.encryptAndHash(payload)
	if err != nil {
		return nil, err
	}
	return concatSlices(ephPK, ctRS, encS, encP1), nil
}

// +checklocks:hs.mu
func (hs *Handshake) readPQIK1Locked(body []byte) ([]byte, error) {
	pkSz, ctSz := hs.suite.kem.pkSize(), hs.suite.kem.ctSize()
	encSSz := pkSz + totalTagLen
	if len(body) < pkSz+ctSz+encSSz+totalTagLen {
		return nil, pqc.ErrOpenFailed
	}
	ephPKBytes := body[:pkSz]
	ctRS := body[pkSz : pkSz+ctSz]
	encS := body[pkSz+ctSz : pkSz+ctSz+encSSz]
	encP1 := body[pkSz+ctSz+encSSz:]

	ephPK, err := hs.suite.kem.parsePublic(ephPKBytes)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	hs.remoteEphPK = ephPK
	hs.sym.mixHash(ephPKBytes)

	ssRS, err := hs.localSK.decapsulate(ctRS)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	defer clearBytes(ssRS)
	hs.sym.mixHash(ctRS)
	hs.sym.mixKey(ssRS)

	sBytes, err := hs.sym.decryptAndHash(encS)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	rpk, err := ParseStaticPublicKey(hs.suite, sBytes)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	if hs.expectedRemotePK != nil && !rpk.Equal(hs.expectedRemotePK) {
		return nil, pqc.ErrOpenFailed
	}
	pt, err := hs.sym.decryptAndHash(encP1)
	if err != nil {
		return nil, err
	}
	hs.remotePK = rpk
	return pt, nil
}

// +checklocks:hs.mu
func (hs *Handshake) writePQIK2Locked(payload []byte) ([]byte, error) {
	ssE, ctE := hs.remoteEphPK.encapsulate()
	defer clearBytes(ssE)
	hs.sym.mixHash(ctE)
	hs.sym.mixKey(ssE)

	ssS, ctS := hs.remotePK.raw.encapsulate()
	defer clearBytes(ssS)
	hs.sym.mixHash(ctS)
	hs.sym.mixKey(ssS)

	encP2, err := hs.sym.encryptAndHash(payload)
	if err != nil {
		return nil, err
	}
	return concatSlices(ctE, ctS, encP2), nil
}

// +checklocks:hs.mu
func (hs *Handshake) readPQIK2Locked(body []byte) ([]byte, error) {
	ctSz := hs.suite.kem.ctSize()
	if len(body) < 2*ctSz+totalTagLen {
		return nil, pqc.ErrOpenFailed
	}
	ctE := body[:ctSz]
	ctS := body[ctSz : 2*ctSz]
	encP2 := body[2*ctSz:]

	ssE, err := hs.ephSK.decapsulate(ctE)
	hs.ephSK.destroy()
	hs.ephSK = nil
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	defer clearBytes(ssE)
	hs.sym.mixHash(ctE)
	hs.sym.mixKey(ssE)

	ssS, err := hs.localSK.decapsulate(ctS)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	defer clearBytes(ssS)
	hs.sym.mixHash(ctS)
	hs.sym.mixKey(ssS)
	return hs.sym.decryptAndHash(encP2)
}

// +checklocks:hs.mu
func (hs *Handshake) writePQXX1Locked(payload []byte) ([]byte, error) {
	ephSK, err := hs.suite.kem.generate()
	if err != nil {
		return nil, err
	}
	hs.ephSK = ephSK
	ephPK := ephSK.public().bytes()
	hs.sym.mixHash(ephPK)
	encP1, err := hs.sym.encryptAndHash(payload)
	if err != nil {
		return nil, err
	}
	return concatSlices(ephPK, encP1), nil
}

// +checklocks:hs.mu
func (hs *Handshake) readPQXX1Locked(body []byte) ([]byte, error) {
	pkSz := hs.suite.kem.pkSize()
	if len(body) < pkSz {
		return nil, pqc.ErrOpenFailed
	}
	ephPKBytes := body[:pkSz]
	ephPK, err := hs.suite.kem.parsePublic(ephPKBytes)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	hs.remoteEphPK = ephPK
	hs.sym.mixHash(ephPKBytes)
	return hs.sym.decryptAndHash(body[pkSz:])
}

// +checklocks:hs.mu
func (hs *Handshake) writePQXX2Locked(payload []byte) ([]byte, error) {
	return hs.writeEncapStaticPayloadLocked(hs.remoteEphPK, payload)
}

// +checklocks:hs.mu
func (hs *Handshake) readPQXX2Locked(body []byte) ([]byte, error) {
	decap := hs.ephSK.decapsulate
	defer func() {
		if hs.ephSK != nil {
			hs.ephSK.destroy()
			hs.ephSK = nil
		}
	}()
	return hs.readDecapStaticPayloadLocked(decap, body)
}

// +checklocks:hs.mu
func (hs *Handshake) writePQXX3Locked(payload []byte) ([]byte, error) {
	return hs.writeEncapStaticPayloadLocked(hs.remotePK.raw, payload)
}

// +checklocks:hs.mu
func (hs *Handshake) readPQXX3Locked(body []byte) ([]byte, error) {
	return hs.readDecapStaticPayloadLocked(hs.localSK.decapsulate, body)
}

// +checklocks:hs.mu
func (hs *Handshake) writePQXX4Locked(payload []byte) ([]byte, error) {
	ssSI, ctSI := hs.remotePK.raw.encapsulate()
	defer clearBytes(ssSI)
	hs.sym.mixHash(ctSI)
	hs.sym.mixKey(ssSI)
	encP4, err := hs.sym.encryptAndHash(payload)
	if err != nil {
		return nil, err
	}
	return concatSlices(ctSI, encP4), nil
}

// +checklocks:hs.mu
func (hs *Handshake) readPQXX4Locked(body []byte) ([]byte, error) {
	ctSz := hs.suite.kem.ctSize()
	if len(body) < ctSz+totalTagLen {
		return nil, pqc.ErrOpenFailed
	}
	ssSI, err := hs.localSK.decapsulate(body[:ctSz])
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	defer clearBytes(ssSI)
	hs.sym.mixHash(body[:ctSz])
	hs.sym.mixKey(ssSI)
	return hs.sym.decryptAndHash(body[ctSz:])
}

// +checklocks:hs.mu
func (hs *Handshake) writeEncapStaticPayloadLocked(target kemPublicKey, payload []byte) ([]byte, error) {
	ss, ct := target.encapsulate()
	defer clearBytes(ss)
	hs.sym.mixHash(ct)
	hs.sym.mixKey(ss)
	encS, err := hs.sym.encryptAndHash(hs.localSK.PublicKey().enc)
	if err != nil {
		return nil, err
	}
	encP, err := hs.sym.encryptAndHash(payload)
	if err != nil {
		return nil, err
	}
	return concatSlices(ct, encS, encP), nil
}

// +checklocks:hs.mu
func (hs *Handshake) readDecapStaticPayloadLocked(decap func([]byte) ([]byte, error), body []byte) ([]byte, error) {
	pkSz, ctSz := hs.suite.kem.pkSize(), hs.suite.kem.ctSize()
	encSSz := pkSz + totalTagLen
	if len(body) < ctSz+encSSz+totalTagLen {
		return nil, pqc.ErrOpenFailed
	}
	ss, err := decap(body[:ctSz])
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	defer clearBytes(ss)
	hs.sym.mixHash(body[:ctSz])
	hs.sym.mixKey(ss)
	sBytes, err := hs.sym.decryptAndHash(body[ctSz : ctSz+encSSz])
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	rpk, err := ParseStaticPublicKey(hs.suite, sBytes)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	if hs.expectedRemotePK != nil && !rpk.Equal(hs.expectedRemotePK) {
		return nil, pqc.ErrOpenFailed
	}
	pt, err := hs.sym.decryptAndHash(body[ctSz+encSSz:])
	if err != nil {
		return nil, err
	}
	hs.remotePK = rpk
	return pt, nil
}

// RemoteStaticPublicKey returns the peer's static public key once received.
// In PQIK Flight 1 and PQXX Flights 2-3 the key is peer-claimed and not yet
// explicitly authenticated until the peer completes its static KEM decapsulation.
func (hs *Handshake) RemoteStaticPublicKey() *StaticPublicKey {
	if hs == nil {
		return nil
	}
	hs.mu.Lock()
	defer hs.mu.Unlock()
	return hs.remotePK
}

// Finish derives transport keys from a completed handshake, wipes handshake secrets, and returns a Session.
func (hs *Handshake) Finish() (*Session, error) {
	if hs == nil {
		return nil, pqc.ErrInvalidInput
	}
	hs.mu.Lock()
	defer hs.mu.Unlock()
	if hs.destroyed {
		return nil, pqc.ErrKeyDestroyed
	}
	if hs.failed || !hs.done {
		return nil, pqc.ErrInvalidInput
	}
	kI2R, kR2I, rCK := hs.sym.split()
	cb := hs.sym.h
	hs.destroyLocked()

	sess := &Session{
		suite:          hs.suite,
		initiator:      hs.initiator,
		ratchetCfg:     hs.ratchet,
		channelBinding: cb,
		remoteStatic:   hs.remotePK,
		ratchetCK:      rCK,
		recvWindow:     newReplayWindow(hs.ratchet.ReplayWindow),
	}
	if hs.initiator {
		sess.sendKey = kI2R
		sess.recvKey = kR2I
	} else {
		sess.sendKey = kR2I
		sess.recvKey = kI2R
	}
	clearBytes(kI2R[:])
	clearBytes(kR2I[:])
	clearBytes(rCK[:])
	return sess, nil
}

// Destroy wipes all handshake state and ephemeral keys. Repeated calls are idempotent.
func (hs *Handshake) Destroy() {
	if hs == nil {
		return
	}
	hs.mu.Lock()
	defer hs.mu.Unlock()
	hs.destroyLocked()
}

// +checklocks:hs.mu
func (hs *Handshake) abortLocked() {
	hs.failed = true
	hs.remotePK = nil
	hs.sym.zeroize()
	if hs.ephSK != nil {
		hs.ephSK.destroy()
		hs.ephSK = nil
	}
}

// +checklocks:hs.mu
func (hs *Handshake) destroyLocked() {
	if hs.destroyed {
		return
	}
	hs.sym.zeroize()
	if hs.ephSK != nil {
		hs.ephSK.destroy()
		hs.ephSK = nil
	}
	hs.destroyed = true
}

func concatSlices(parts ...[]byte) []byte {
	n := 0
	for _, p := range parts {
		n += len(p)
	}
	out := make([]byte, 0, n)
	for _, p := range parts {
		out = append(out, p...)
	}
	return out
}
