package cascade

import (
	"bytes"
	"context"
	"crypto/ecdh"
	"errors"
	"sync"

	"gosuda.org/pqc"
	"gosuda.org/pqc/curve/decaf448"
	"gosuda.org/pqc/internal/policy"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/internal/wire"
)

// Handshake executes a stateful CascadePQS v3 PatternXX (4-flight) or PatternIK (2-flight) handshake.
type Handshake struct {
	suite         Suite
	localIdentity *Identity // zeroize:borrowed
	peer          PeerPolicy
	resolver      PSKResolver
	resolverInto  PSKResolverInto

	mu sync.Mutex
	// +checklocks:mu
	initialized bool
	// +checklocks:mu
	requirePSK bool
	// +checklocks:mu
	context []byte // zeroize:public
	// +checklocks:mu
	pskHint []byte // zeroize:public
	// +checklocks:mu
	headerMask bool
	// +checklocks:mu
	replayWindow uint64
	// +checklocks:mu
	patternKnown bool
	// +checklocks:mu
	core pqsHandshakeState
	// +checklocks:mu
	destroyed bool
	// +checklocks:mu
	pendingCallback bool
	// +checklocks:mu
	st transcriptState
	// +checklocks:mu
	split splitKeys
	// +checklocks:mu
	remoteStatic *StaticPublicKey // zeroize:public
	// +checklocks:mu
	usedPSK bool
	// +checklocks:mu
	modeStr string
	// +checklocks:mu
	kPake [64]byte
	// +checklocks:mu
	kSym [64]byte
	// +checklocks:mu
	startHeader [2]byte // zeroize:public
	// +checklocks:mu
	cpaceX *decaf448.Scalar
	// +checklocks:mu
	localYI [decaf448.ElementSize]byte // zeroize:public
	// +checklocks:mu
	ephDecaf *decaf448.Scalar
	// +checklocks:mu
	ephP521 *ecdh.PrivateKey
	// +checklocks:mu
	ephPQ []pqc.KEMDecapsulator
	// +checklocks:mu
	remoteYI decaf448.DynamicPoint
	// +checklocks:mu
	remoteEIBytes []byte // zeroize:public
	// +checklocks:mu
	remoteERBytes []byte // zeroize:public
	// +checklocks:mu
	remoteEkI [][]byte // zeroize:public
	// +checklocks:mu
	transcriptHash [64]byte // zeroize:public
}

type handshakeSetup struct {
	identity *Identity
	peer     PeerPolicy
	context  []byte
	datagram DatagramConfig
	client   bool
}

func newHandshake(setup handshakeSetup, auth authConfig) (*Handshake, error) {
	if err := setup.identity.checkAlive(); err != nil {
		return nil, err
	}
	suite := setup.identity.suite
	if err := setup.peer.validate(suite); err != nil {
		return nil, err
	}
	if err := auth.validate(suite, setup.peer); err != nil {
		return nil, err
	}
	if err := suite.handshakePolicy(); err != nil {
		return nil, err
	}
	win, err := validateHandshakeLimits(setup, auth.hint)
	if err != nil {
		return nil, err
	}
	return buildHandshake(setup, auth, suite, win)
}

func validateHandshakeLimits(setup handshakeSetup, hint []byte) (uint64, error) {
	if len(setup.context) > maxContextLen {
		return 0, pqc.ErrContextTooLong
	}
	if len(hint) > maxPSKHintLen {
		return 0, pqc.ErrInvalidInput
	}
	win := setup.datagram.ReplayWindow
	if win < 0 || win > MaxReplayWindow {
		return 0, pqc.ErrInvalidInput
	}
	if win == 0 {
		return DefaultReplayWindow, nil
	}
	return uint64(win), nil
}

func buildHandshake(setup handshakeSetup, auth authConfig, suite Suite, win uint64) (*Handshake, error) {
	start, err := setup.clientStart(suite)
	if err != nil {
		return nil, err
	}
	defer start.transcript.destroy()
	kp, ks, mode, err := auth.derive()
	defer subtleext.ClearBytes(kp[:])
	defer subtleext.ClearBytes(ks[:])
	if err != nil {
		return nil, err
	}
	return &Handshake{
		suite:         suite,
		initialized:   true,
		localIdentity: setup.identity,
		peer:          setup.peer,
		resolver:      auth.resolver,
		resolverInto:  auth.resolverInto,
		requirePSK:    auth.kind == authRequireResolver,
		context:       bytes.Clone(setup.context),
		pskHint:       bytes.Clone(auth.hint),
		headerMask:    setup.datagram.HeaderMask,
		replayWindow:  win,
		patternKnown:  setup.client,
		core:          start.core,
		st:            start.transcript,
		remoteStatic:  start.remote,
		startHeader:   start.header,
		usedPSK:       mode == "PSK",
		modeStr:       mode,
		kPake:         kp,
		kSym:          ks,
	}, nil
}

// NewClient creates a client handshake. A pinned peer selects IK; other policies select XX.
func NewClient(cfg ClientConfig) (*Handshake, error) {
	var auth authConfig
	if cfg.Auth != nil {
		if policy.IsNil(cfg.Auth) {
			return nil, pqc.ErrInvalidInput
		}
		auth = cfg.Auth.clientAuth()
	}
	setup := handshakeSetup{identity: cfg.Identity, peer: cfg.Peer, context: cfg.Context, datagram: cfg.Datagram, client: true}
	return newHandshake(setup, auth)
}

type clientHandshakeStart struct {
	core       pqsHandshakeState
	transcript transcriptState
	remote     *StaticPublicKey // zeroize:public
	header     [wire.StartHeaderSize]byte
}

func (setup handshakeSetup) clientStart(suite Suite) (clientHandshakeStart, error) {
	if !setup.client {
		return clientHandshakeStart{}, nil
	}
	pat, mode := patternCoreXX, pqc.ModeXX
	var ikStaticRaw []byte
	if pin := setup.peer.pinned; pin != nil {
		pat, mode = patternCoreIK, pqc.ModeIK
		ikStaticRaw = pin.raw
	}
	sh := wire.EncodeStartHeader(wire.StartHeader{
		Version: pqc.WireVersion,
		Mode:    mode,
		SuiteID: suite.ID(),
	})
	st, err := initTranscript(sh, setup.context, ikStaticRaw)
	if err != nil {
		return clientHandshakeStart{}, err
	}
	return clientHandshakeStart{initHandshakeCore(pat, true).Next, st, setup.peer.pinned, sh}, nil
}

// NewServer creates a server handshake that selects XX or IK from Flight 1.
func NewServer(cfg ServerConfig) (*Handshake, error) {
	var auth authConfig
	if cfg.Auth != nil {
		if policy.IsNil(cfg.Auth) {
			return nil, pqc.ErrInvalidInput
		}
		auth = cfg.Auth.serverAuth()
	}
	setup := handshakeSetup{identity: cfg.Identity, peer: cfg.Peer, context: cfg.Context, datagram: cfg.Datagram}
	return newHandshake(setup, auth)
}

// WriteFlight produces the next outgoing handshake flight, appending it to dst.
func (h *Handshake) WriteFlight(dst, appPayload []byte) ([]byte, error) {
	if h == nil {
		return nil, pqc.ErrInvalidKey
	}
	h.mu.Lock()
	defer h.mu.Unlock()
	if err := h.checkActiveLocked(); err != nil {
		return nil, err
	}
	if !h.patternKnown {
		return nil, pqc.ErrInvalidInput
	}
	if h.core.Pattern == patternCoreXX {
		return h.writeXXLocked(dst, appPayload)
	}
	return h.writeIKLocked(dst, appPayload)
}

// ReadFlight authenticates and processes the next incoming handshake flight.
func (h *Handshake) ReadFlight(flight []byte) ([]byte, error) {
	return h.ReadFlightContext(context.Background(), flight)
}

// ReadFlightContext passes ctx to the peer verifier and PSK resolver. If a
// callback returns after cancellation, the context error takes precedence.
// A canceled context or rejected peer never returns application data.
func (h *Handshake) ReadFlightContext(ctx context.Context, flight []byte) ([]byte, error) {
	if h == nil {
		return nil, pqc.ErrInvalidKey
	}
	if ctx == nil {
		return nil, pqc.ErrInvalidInput
	}
	if err := ctx.Err(); err != nil {
		return nil, err
	}
	result, err := h.readFlightStep(flight)
	if err != nil {
		return nil, err
	}
	switch {
	case result.pendingIK:
		return nil, h.finishServerIKF1(ctx, &result.ik)
	case result.verify != nil:
		err = h.finishPeerVerification(ctx, result.verify)
	default:
		err = ctx.Err()
		if err != nil {
			h.Destroy()
		}
	}
	if err != nil {
		subtleext.ClearBytes(result.payload)
		return nil, err
	}
	return result.payload, nil
}

type flightRead struct {
	ik        ikF1Parsed
	pendingIK bool
	verify    *StaticPublicKey // zeroize:public
	payload   []byte
}

func (h *Handshake) readFlightStep(flight []byte) (flightRead, error) {
	h.mu.Lock()
	defer h.mu.Unlock()
	if err := h.checkActiveLocked(); err != nil {
		return flightRead{}, err
	}
	if !h.patternKnown {
		return h.readServerF1Locked(flight)
	}
	if h.core.Pattern == patternCoreIK {
		payload, err := h.readIKLocked(flight)
		return flightRead{payload: payload}, err
	}
	oldPeer := h.remoteStatic
	payload, err := h.readXXLocked(flight)
	if err != nil {
		return flightRead{}, err
	}
	result := flightRead{payload: payload}
	if h.peer.verify != nil && oldPeer == nil && h.remoteStatic != nil {
		h.pendingCallback = true
		result.verify = h.remoteStatic
	}
	return result, nil
}

func (h *Handshake) finishPeerVerification(ctx context.Context, peer *StaticPublicKey) error {
	committed := false
	defer func() {
		if !committed {
			h.Destroy()
		}
	}()
	if err := h.verifyPeer(ctx, peer); err != nil {
		return err
	}
	h.mu.Lock()
	defer h.mu.Unlock()
	if h.destroyed {
		return pqc.ErrKeyDestroyed
	}
	h.pendingCallback = false
	committed = true
	return nil
}

func (h *Handshake) verifyPeer(ctx context.Context, peer *StaticPublicKey) error {
	if err := ctx.Err(); err != nil {
		return err
	}
	if h.peer.verify == nil {
		return nil
	}
	err := h.peer.verify(ctx, peer)
	if ctx.Err() != nil {
		return ctx.Err()
	}
	if err != nil {
		return errors.Join(pqc.ErrOpenFailed, err)
	}
	return nil
}

// Done reports whether the handshake has completed all flights and is ready for Finish.
func (h *Handshake) Done() bool {
	if h == nil {
		return false
	}
	h.mu.Lock()
	defer h.mu.Unlock()
	return h.initialized && !h.destroyed && !h.pendingCallback && h.patternKnown &&
		!h.core.Failed && h.core.Finished && !h.core.SplitDone
}

// Finish finalizes a completed handshake into a live transport Session and SessionInfo,
// wiping all ephemeral handshake secrets from h.
func (h *Handshake) Finish() (*Session, *SessionInfo, error) {
	if h == nil {
		return nil, nil, pqc.ErrInvalidKey
	}
	h.mu.Lock()
	defer h.mu.Unlock()
	if err := h.checkActiveLocked(); err != nil {
		return nil, nil, err
	}
	if !h.patternKnown {
		return nil, nil, pqc.ErrInvalidInput
	}
	res, sessCore := stepHandshakeSplitCore(h.core)
	h.core = res.Next
	if res.ErrCode != errPQSOK || sessCore.Failed {
		if res.ZeroizeSecrets {
			h.destroyLocked()
		}
		if res.ErrCode == errPQSNotFinished {
			return nil, nil, pqc.ErrInvalidInput
		}
		return nil, nil, pqc.ErrKeyDestroyed
	}
	sess, err := newSession(sessionInitParams{
		suite:          h.suite,
		initiator:      h.core.Initiator,
		usedPSK:        h.usedPSK,
		headerMask:     h.headerMask,
		replayWindow:   h.replayWindow,
		localStaticRaw: h.localIdentity.pub.raw,
		peerStaticRaw:  h.remoteStatic.raw,
		keys:           &h.split,
		core:           sessCore,
	})
	if err != nil {
		h.destroyLocked()
		return nil, nil, err
	}
	info := &SessionInfo{
		Suite:          h.suite.clone(),
		Pattern:        Pattern(h.core.Pattern),
		PeerStatic:     h.remoteStatic,
		UsedPSK:        h.usedPSK,
		TranscriptHash: h.transcriptHash,
	}
	h.destroyLocked()
	return sess, info, nil
}

// Destroy wipes all ephemeral secrets and transcript keys from h.
// Repeated calls are idempotent.
//
//go:noinline
func (h *Handshake) Destroy() {
	if h == nil {
		return
	}
	h.mu.Lock()
	defer h.mu.Unlock()
	h.destroyLocked()
}

// +checklocks:h.mu
func (h *Handshake) checkActiveLocked() error {
	if !h.initialized {
		return pqc.ErrInvalidKey
	}
	if h.destroyed || h.core.Failed {
		return pqc.ErrKeyDestroyed
	}
	if h.pendingCallback {
		return pqc.ErrInvalidInput
	}
	return nil
}

// +checklocks:h.mu
func (h *Handshake) wipeEphemeralLocked() {
	if h.cpaceX != nil {
		h.cpaceX.Destroy()
		h.cpaceX = nil
	}
	if h.ephDecaf != nil {
		h.ephDecaf.Destroy()
		h.ephDecaf = nil
	}
	h.ephP521 = nil
	for i := range h.ephPQ {
		if h.ephPQ[i] != nil {
			h.ephPQ[i].Destroy()
			h.ephPQ[i] = nil
		}
	}
	h.ephPQ = nil
}

// +checklocks:h.mu
func (h *Handshake) destroyLocked() {
	h.st.destroy()
	h.split.clear()
	subtleext.ClearBytes(h.kPake[:])
	subtleext.ClearBytes(h.kSym[:])
	h.wipeEphemeralLocked()
	h.pendingCallback = false
	h.destroyed = true
}

// +checklocks:h.mu
func (h *Handshake) failFatalLocked(step pqsHandshakeStep) error {
	h.core = step.Next
	if step.ZeroizeSecrets {
		h.destroyLocked()
	}
	return pqc.ErrOpenFailed
}

// +checklocks:h.mu
func (h *Handshake) readServerF1Locked(flight []byte) (flightRead, error) {
	sh, _, err := wire.DecodeStartHeaderForModes(flight, h.suite.ID(), pqc.ModeXX, pqc.ModeIK)
	if err != nil {
		return flightRead{}, pqc.ErrOpenFailed
	}
	if sh.Mode == pqc.ModeXX {
		return flightRead{}, h.readServerXXF1Locked(flight)
	}
	return h.readServerIKF1Locked(flight)
}

func (h *Handshake) generateEphemeralPQ() ([]pqc.KEMDecapsulator, []byte, error) {
	dks := make([]pqc.KEMDecapsulator, len(h.suite.stages))
	ek := make([]byte, 0, h.suite.ekSize())
	for i, st := range h.suite.stages {
		dk, err := st.GenerateKey()
		if err != nil {
			destroyKEMSlice(dks)
			return nil, nil, err
		}
		dks[i] = dk
		ek = append(ek, dk.PublicKey()...)
	}
	return dks, ek, nil
}

func (h *Handshake) parseAndValidateEK(ekBytes []byte) ([][]byte, error) {
	if len(ekBytes) != h.suite.ekSize() {
		return nil, pqc.ErrOpenFailed
	}
	eks := make([][]byte, len(h.suite.stages))
	off := 0
	for i, st := range h.suite.stages {
		end := off + st.PublicKeySize()
		if err := st.ValidatePublicKey(ekBytes[off:end]); err != nil {
			return nil, pqc.ErrOpenFailed
		}
		cp := make([]byte, end-off)
		copy(cp, ekBytes[off:end])
		eks[i] = cp
		off = end
	}
	return eks, nil
}

func (h *Handshake) encapsToStages(pks [][]byte) (ct []byte, ss [][]byte, err error) {
	ct = make([]byte, 0, h.suite.ctSize())
	ss = make([][]byte, len(h.suite.stages))
	for i, st := range h.suite.stages {
		s, c, e := st.Encapsulate(pks[i])
		if e != nil {
			clearByteSlices(ss)
			return nil, nil, e
		}
		ss[i] = s
		ct = append(ct, c...)
	}
	return ct, ss, nil
}

// +checklocks:h.mu
func (h *Handshake) decapsEphemeralPQLocked(ctBytes []byte) ([][]byte, error) {
	if len(ctBytes) != h.suite.ctSize() || len(h.ephPQ) != len(h.suite.stages) {
		return nil, pqc.ErrOpenFailed
	}
	ss := make([][]byte, len(h.suite.stages))
	off := 0
	for i, st := range h.suite.stages {
		end := off + st.CiphertextSize()
		s, err := h.ephPQ[i].Decapsulate(ctBytes[off:end])
		if err != nil {
			clearByteSlices(ss)
			return nil, pqc.ErrOpenFailed
		}
		ss[i] = s
		off = end
	}
	return ss, nil
}

func (h *Handshake) decapsStaticPQ(ctBytes []byte) ([][]byte, error) {
	if len(ctBytes) != h.suite.ctSize() {
		return nil, pqc.ErrOpenFailed
	}
	ss := make([][]byte, len(h.suite.stages))
	off := 0
	for i, st := range h.suite.stages {
		end := off + st.CiphertextSize()
		s, err := h.localIdentity.decapsStaticStage(i, ctBytes[off:end])
		if err != nil {
			clearByteSlices(ss)
			return nil, err
		}
		ss[i] = s
		off = end
	}
	return ss, nil
}

func mixPQSS(st *transcriptState, ss [][]byte) error {
	for _, s := range ss {
		if err := st.mixKey(s); err != nil {
			return err
		}
	}
	return nil
}

func computeEphDH(s Suite, dSc *decaf448.Scalar, pSc *ecdh.PrivateKey, peerRaw []byte) ([]byte, error) {
	if s.isCPace() {
		bp, err := decaf448.NewBasePoint(peerRaw)
		if err != nil {
			return nil, pqc.ErrOpenFailed
		}
		ss, err := dSc.DH(bp)
		if err != nil {
			return nil, pqc.ErrOpenFailed
		}
		out := make([]byte, decaf448.ElementSize)
		copy(out, ss[:])
		subtleext.Clear56(&ss)
		return out, nil
	}
	peerPK, err := ecdh.P521().NewPublicKey(peerRaw)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	return pSc.ECDH(peerPK)
}
