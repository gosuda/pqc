package cascade

import (
	"crypto/ecdh"
	"crypto/fips140"
	"sync"

	"gosuda.org/pqc"
	"gosuda.org/pqc/curve/decaf448"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/internal/wire"
)

// Handshake executes a stateful CascadePQS v3 PatternXX (4-flight) or PatternIK (2-flight) handshake.
type Handshake struct {
	suite         Suite
	initiator     bool
	localIdentity *Identity        // zeroize:borrowed
	pinnedRemote  *StaticPublicKey // zeroize:public
	pskResolver   PSKResolver
	hasStaticPSK  bool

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
	resolving bool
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

type validatedConfig struct {
	suite        Suite
	replayWindow uint64
	context      []byte
	pskHint      []byte
	pskRaw       []byte
	hasStaticPSK bool
}

func validateConfig(cfg *Config, isClient bool) (validatedConfig, error) {
	if cfg == nil {
		return validatedConfig{}, pqc.ErrInvalidInput
	}
	suite, err := resolveConfigSuite(cfg.Suite)
	if err != nil {
		return validatedConfig{}, err
	}
	if err := validateConfigIdentities(cfg, suite); err != nil {
		return validatedConfig{}, err
	}
	if err := validateConfigPSKFlags(cfg, isClient); err != nil {
		return validatedConfig{}, err
	}
	pskRaw, hasStaticPSK, err := extractConfigPSK(cfg, suite)
	if err != nil {
		return validatedConfig{}, err
	}
	if err := validateConfigLimits(cfg, suite); err != nil {
		subtleext.ClearBytes(pskRaw)
		return validatedConfig{}, err
	}
	win := uint64(DefaultReplayWindow)
	if cfg.ReplayWindow > 0 {
		win = uint64(cfg.ReplayWindow)
	}
	return validatedConfig{
		suite:        suite,
		replayWindow: win,
		context:      append([]byte(nil), cfg.Context...),
		pskHint:      append([]byte(nil), cfg.PSKHint...),
		pskRaw:       pskRaw,
		hasStaticPSK: hasStaticPSK,
	}, nil
}

func resolveConfigSuite(s Suite) (Suite, error) {
	if s.isZero() {
		return Default(), nil
	}
	if !s.valid() {
		return Suite{}, pqc.ErrUnsupportedSuite
	}
	return s.clone(), nil
}

func validateConfigIdentities(cfg *Config, suite Suite) error {
	if err := cfg.LocalIdentity.checkAlive(); err != nil {
		return err
	}
	if cfg.LocalIdentity.suite.ID() != suite.ID() {
		return pqc.ErrSuiteMismatch
	}
	if cfg.RemoteStatic != nil {
		if !cfg.RemoteStatic.suite.valid() || len(cfg.RemoteStatic.raw) == 0 {
			return pqc.ErrInvalidKey
		}
		if cfg.RemoteStatic.suite.ID() != suite.ID() {
			return pqc.ErrSuiteMismatch
		}
	}
	return nil
}

func validateConfigLimits(cfg *Config, suite Suite) error {
	if suite.isAESGCM() && fips140.Enforced() {
		return pqc.ErrUnsupportedSuite
	}
	if len(cfg.Context) > maxContextLen {
		return pqc.ErrContextTooLong
	}
	if len(cfg.PSKHint) > maxPSKHintLen {
		return pqc.ErrInvalidInput
	}
	if cfg.ReplayWindow < 0 || cfg.ReplayWindow > MaxReplayWindow {
		return pqc.ErrInvalidInput
	}
	return nil
}

func validateConfigPSKFlags(cfg *Config, isClient bool) error {
	if cfg.PSK != nil && cfg.PSKResolver != nil {
		return pqc.ErrInvalidInput
	}
	if isClient && cfg.PSKResolver != nil {
		return pqc.ErrInvalidInput
	}
	if cfg.RequirePSK && cfg.PSK == nil && cfg.PSKResolver == nil {
		return pqc.ErrInvalidInput
	}
	return nil
}

func extractConfigPSK(cfg *Config, suite Suite) ([]byte, bool, error) {
	if cfg.PSK == nil {
		return nil, false, nil
	}
	raw, err := cfg.PSK.snapshot()
	if err != nil {
		return nil, false, err
	}
	if !suite.isCPace() && len(raw) < minFIPSPSKSize {
		subtleext.ClearBytes(raw)
		return nil, false, pqc.ErrInvalidKey
	}
	return raw, true, nil
}

func initHandshakePSKMaterial(cfg *Config, vc validatedConfig) (kp, ks [64]byte, usedPSK bool, modeStr string, err error) {
	if vc.hasStaticPSK {
		kp, ks, err = derivePSKMaterial(vc.pskRaw)
		subtleext.ClearBytes(vc.pskRaw)
		if err != nil {
			subtleext.ClearBytes(kp[:])
			subtleext.ClearBytes(ks[:])
			return kp, ks, false, "", err
		}
		return kp, ks, true, "PSK", nil
	}
	if cfg.PSKResolver == nil {
		var zero32 [32]byte
		kp, ks, err = derivePSKMaterial(zero32[:])
		if err != nil {
			subtleext.ClearBytes(kp[:])
			subtleext.ClearBytes(ks[:])
			return kp, ks, false, "", err
		}
		return kp, ks, false, "NOPSK", nil
	}
	return kp, ks, false, "", nil
}

// NewClient creates a CascadePQS v3 client Handshake.
// Passing cfg.RemoteStatic == nil selects PatternXX; passing non-nil RemoteStatic selects PatternIK.
func NewClient(cfg *Config) (*Handshake, error) {
	vc, err := validateConfig(cfg, true)
	if err != nil {
		return nil, err
	}
	kp, ks, usedPSK, modeStr, err := initHandshakePSKMaterial(cfg, vc)
	if err != nil {
		return nil, err
	}
	pat := patternCoreXX
	mode := pqc.ModeXX
	var ikStaticRaw []byte
	if cfg.RemoteStatic != nil {
		pat = patternCoreIK
		mode = pqc.ModeIK
		ikStaticRaw = cfg.RemoteStatic.raw
	}
	sh := wire.EncodeStartHeader(wire.StartHeader{
		Version: pqc.WireVersion,
		Mode:    mode,
		SuiteID: vc.suite.ID(),
	})
	st, err := initTranscript(sh, vc.context, ikStaticRaw)
	if err != nil {
		subtleext.ClearBytes(kp[:])
		subtleext.ClearBytes(ks[:])
		return nil, err
	}
	return &Handshake{
		suite:         vc.suite,
		initialized:   true,
		initiator:     true,
		localIdentity: cfg.LocalIdentity,
		requirePSK:    cfg.RequirePSK,
		hasStaticPSK:  vc.hasStaticPSK,
		context:       vc.context,
		pskHint:       vc.pskHint,
		headerMask:    cfg.HeaderMask,
		replayWindow:  vc.replayWindow,
		patternKnown:  true,
		core:          initHandshakeCore(pat, true).Next,
		st:            st,
		remoteStatic:  cfg.RemoteStatic,
		usedPSK:       usedPSK,
		modeStr:       modeStr,
		kPake:         kp,
		kSym:          ks,
		startHeader:   sh,
	}, nil
}

// NewServer creates a CascadePQS v3 server Handshake that auto-dispatches PatternXX vs PatternIK
// from the Flight 1 StartHeader mode nibble.
func NewServer(cfg *Config) (*Handshake, error) {
	vc, err := validateConfig(cfg, false)
	if err != nil {
		return nil, err
	}
	kp, ks, usedPSK, modeStr, err := initHandshakePSKMaterial(cfg, vc)
	if err != nil {
		return nil, err
	}
	return &Handshake{
		suite:         vc.suite,
		initialized:   true,
		initiator:     false,
		localIdentity: cfg.LocalIdentity,
		pinnedRemote:  cfg.RemoteStatic,
		pskResolver:   cfg.PSKResolver,
		requirePSK:    cfg.RequirePSK,
		hasStaticPSK:  vc.hasStaticPSK,
		context:       vc.context,
		pskHint:       vc.pskHint,
		headerMask:    cfg.HeaderMask,
		replayWindow:  vc.replayWindow,
		usedPSK:       usedPSK,
		modeStr:       modeStr,
		kPake:         kp,
		kSym:          ks,
	}, nil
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
	if h == nil {
		return nil, pqc.ErrInvalidKey
	}
	parsed, needResolve, appPayload, err := h.readFlightStep(flight)
	if err != nil || !needResolve {
		return appPayload, err
	}
	return nil, h.finishResolvedIKF1(&parsed)
}

func (h *Handshake) readFlightStep(flight []byte) (parsed ikF1Parsed, needResolve bool, appPayload []byte, err error) {
	h.mu.Lock()
	defer h.mu.Unlock()
	if err := h.checkActiveLocked(); err != nil {
		return ikF1Parsed{}, false, nil, err
	}
	if !h.patternKnown {
		parsed, needResolve, err = h.readServerF1Locked(flight)
		return parsed, needResolve, nil, err
	}
	if h.core.Pattern == patternCoreXX {
		appPayload, err = h.readXXLocked(flight)
		return ikF1Parsed{}, false, appPayload, err
	}
	appPayload, err = h.readIKLocked(flight)
	return ikF1Parsed{}, false, appPayload, err
}

// Done reports whether the handshake has completed all flights and is ready for Finish.
func (h *Handshake) Done() bool {
	if h == nil {
		return false
	}
	h.mu.Lock()
	defer h.mu.Unlock()
	return h.initialized && !h.destroyed && !h.resolving && h.patternKnown &&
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
		PeerConfirmed:  h.core.Initiator,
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
	if h.resolving {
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
func (h *Handshake) readServerF1Locked(flight []byte) (ikF1Parsed, bool, error) {
	sh, _, err := wire.DecodeStartHeaderForModes(flight, h.suite.ID(), pqc.ModeXX, pqc.ModeIK)
	if err != nil {
		return ikF1Parsed{}, false, pqc.ErrOpenFailed
	}
	if sh.Mode == pqc.ModeXX {
		return ikF1Parsed{}, false, h.readServerXXF1Locked(flight)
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
