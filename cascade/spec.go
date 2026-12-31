package cascade

import (
	"crypto/fips140"
	"crypto/rand"
	"errors"
	"sync"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/kem/mlkem"
)

// Pattern identifies the CascadePQS v2 handshake pattern.
type Pattern uint8

// Handshake patterns supported by CascadePQS v2.
const (
	// PatternXX is the 2-RTT, 4-flight mutually authenticated handshake for an unknown responder key.
	PatternXX Pattern = iota + 1
	// PatternIK is the 1-RTT, 2-flight handshake when the responder static key is known (and for XX resumption).
	PatternIK
)

// Sentinel errors returned by CascadePQS v2 handshake and session operations.
var (
	// ErrPSKNotFound signals that PSKResolver found no matching or unexpired pre-shared key.
	ErrPSKNotFound = errors.New("pqc/cascade: psk not found")
	// ErrNotConfirmed signals that Responder NextPSK export is blocked until the first authenticated inbound frame.
	ErrNotConfirmed = errors.New("pqc/cascade: peer static key not yet confirmed")
)

const (
	masterSeedSize         = 32
	minFIPSPSKSize         = 32
	maxContextLen          = 255
	maxPSKHintLen          = 1024
	maxIdentitySeedTries   = 1024
	confirmTagSize         = 32
	datagramHeaderSize     = 9
	aesGCMIVSize           = 12
	aegisIVSize            = 32
	aesGCMTagSize          = 16
	aegisTagSize           = 32
	maxDatagramAESGCM      = 64 * 1024
	maxDatagramAEGIS       = 1 << 20
	minStreamFrameSize     = 1024
	defaultStreamFrameSize = 64 * 1024
	cpaceISKDomain         = "CPaceDecaf448_ISK"
)

// Suite represents a validated CascadePQS v2 cryptographic profile.
type Suite struct {
	spec   pqc.SuiteSpec
	stages []pqc.KEM
}

func builtInSuite(id pqc.SuiteID) Suite {
	spec, _ := pqc.LookupSuiteSpec(id)
	return Suite{
		spec:   spec,
		stages: []pqc.KEM{mlkem.MLKEM1024()},
	}
}

// Default returns the default CascadePQS v2 suite 0x21 (CPace-decaf448 + ML-KEM-1024 + AEGIS-256-CMT).
func Default() Suite { return builtInSuite(pqc.SuiteCascadeDecaf448MLKEM1024AEGIS256) }

// FIPS returns the FIPS-delegated CascadePQS v2 suite 0x11 (P-521 + ML-KEM-1024 + AES-256-GCM).
func FIPS() Suite { return builtInSuite(pqc.SuiteCascadeP521MLKEM1024AES256GCM) }

// SuiteByID looks up a baseline CascadePQS v2 suite (0x11 or 0x21) by SuiteID.
func SuiteByID(id pqc.SuiteID) (Suite, error) {
	switch id {
	case pqc.SuiteCascadeDecaf448MLKEM1024AEGIS256:
		return Default(), nil
	case pqc.SuiteCascadeP521MLKEM1024AES256GCM:
		return FIPS(), nil
	default:
		return Suite{}, pqc.ErrUnsupportedSuite
	}
}

// NewSuite constructs a validated 2-stage or 3-stage CascadePQS v2 Suite against
// the immutable root SuiteSpec table without any global registration.
func NewSuite(id pqc.SuiteID, stages ...pqc.KEM) (Suite, error) {
	spec, ok := pqc.LookupSuiteSpec(id)
	if !ok || spec.Family != pqc.FamilyCascade {
		return Suite{}, pqc.ErrUnsupportedSuite
	}
	if err := validateSuiteSpecAndStages(spec, stages); err != nil {
		return Suite{}, err
	}
	cp := make([]pqc.KEM, len(stages))
	copy(cp, stages)
	return Suite{spec: spec, stages: cp}, nil
}

func validateSuiteSpecAndStages(spec pqc.SuiteSpec, stages []pqc.KEM) error {
	if !isSupportedCascadeSpec(spec) {
		return pqc.ErrUnsupportedSuite
	}
	if spec.StageCount < 2 || spec.StageCount > 3 || len(stages) != int(spec.StageCount)-1 {
		return pqc.ErrInvalidInput
	}
	totalPK := spec.ClassicalKEM.PublicKeySize()
	for _, st := range stages {
		if !isValidKEMStage(st) {
			return pqc.ErrInvalidInput
		}
		totalPK += st.PublicKeySize()
	}
	if totalPK != spec.KEMPKSize {
		return pqc.ErrInvalidInput
	}
	return nil
}

func isSupportedCascadeSpec(spec pqc.SuiteSpec) bool {
	classOK := spec.ClassicalKEM == pqc.ClassicalKEMDecaf448 || spec.ClassicalKEM == pqc.ClassicalKEMP521
	aeadOK := spec.AEAD == pqc.AEADAEGIS256CMT || spec.AEAD == pqc.AEADAES256GCM
	return classOK && aeadOK
}

func isValidKEMStage(st pqc.KEM) bool {
	if st == nil || st.SeedSize() <= 0 || st.PublicKeySize() <= 0 || st.CiphertextSize() <= 0 {
		return false
	}
	return st.SharedKeySize() > 0 && st.SharedKeySize() <= 64
}

func (s Suite) isZero() bool { return s.spec.ID == 0 && len(s.stages) == 0 }

func (s Suite) valid() bool {
	return s.spec.ID != 0 && s.spec.Family == pqc.FamilyCascade &&
		(s.spec.StageCount == 2 || s.spec.StageCount == 3) &&
		len(s.stages) == int(s.spec.StageCount)-1
}

func (s Suite) clone() Suite {
	if !s.valid() {
		return Suite{}
	}
	cp := make([]pqc.KEM, len(s.stages))
	copy(cp, s.stages)
	return Suite{spec: s.spec, stages: cp}
}

func (s Suite) isCPace() bool  { return s.spec.ClassicalKEM == pqc.ClassicalKEMDecaf448 }
func (s Suite) isAESGCM() bool { return s.spec.AEAD == pqc.AEADAES256GCM }

func (s Suite) ivLen() int {
	if s.isAESGCM() {
		return aesGCMIVSize
	}
	return aegisIVSize
}

func (s Suite) hsTagSize() int {
	if s.isAESGCM() {
		return aesGCMHSTagSize
	}
	return aegisTagSize
}

func (s Suite) trTagSize() int {
	if s.isAESGCM() {
		return aesGCMTagSize
	}
	return aegisTagSize
}

func (s Suite) maxDatagramPlaintext() int {
	if s.isAESGCM() {
		return maxDatagramAESGCM
	}
	return maxDatagramAEGIS
}

func (s Suite) maxStreamFrameSize() int {
	if s.isAESGCM() {
		return maxDatagramAESGCM
	}
	return maxDatagramAEGIS
}

func (s Suite) pk0Size() int { return s.spec.ClassicalKEM.PublicKeySize() }

func (s Suite) ekSize() int {
	n := 0
	for _, st := range s.stages {
		n += st.PublicKeySize()
	}
	return n
}

func (s Suite) ctSize() int {
	n := 0
	for _, st := range s.stages {
		n += st.CiphertextSize()
	}
	return n
}

// ID returns the 16-bit SuiteID of s.
func (s Suite) ID() pqc.SuiteID { return s.spec.ID }

// Name returns the canonical suite name, or "cascade-invalid" for invalid suites.
func (s Suite) Name() string {
	if !s.valid() {
		return "cascade-invalid"
	}
	return s.spec.Name
}

// Spec returns the immutable SuiteSpec metadata for s.
func (s Suite) Spec() pqc.SuiteSpec { return s.spec }

// Security returns the baseline security metadata for s, or a zero value for invalid suites.
func (s Suite) Security() pqc.Security {
	if !s.valid() {
		return pqc.Security{}
	}
	return s.spec.Security
}

// PSK holds a suite-agnostic pre-shared key for CascadePQS v2 handshakes
// with concurrent-safe Destroy.
type PSK struct {
	mu sync.RWMutex
	// +checklocks:mu
	destroyed bool
	// +checklocks:mu
	raw []byte
}

// GeneratePSK generates a fresh random 32-byte pre-shared key.
func GeneratePSK() (*PSK, error) {
	raw := make([]byte, 32)
	_, _ = rand.Read(raw)
	return &PSK{raw: raw}, nil
}

// NewPSK copies secret into a new PSK. It returns pqc.ErrInvalidKey for an
// empty secret, or for one shorter than 32 bytes under GODEBUG=fips140=only.
func NewPSK(secret []byte) (*PSK, error) {
	if len(secret) == 0 || (fips140.Enforced() && len(secret) < minFIPSPSKSize) {
		return nil, pqc.ErrInvalidKey
	}
	cp := make([]byte, len(secret))
	copy(cp, secret)
	return &PSK{raw: cp}, nil
}

func (p *PSK) snapshot() ([]byte, error) {
	if p == nil {
		return nil, pqc.ErrInvalidKey
	}
	p.mu.RLock()
	defer p.mu.RUnlock()
	if p.destroyed {
		return nil, pqc.ErrKeyDestroyed
	}
	if len(p.raw) == 0 {
		return nil, pqc.ErrInvalidKey
	}
	out := make([]byte, len(p.raw))
	copy(out, p.raw)
	return out, nil
}

// Destroy wipes raw PSK bytes from p. Repeated calls are idempotent.
//
//go:noinline
func (p *PSK) Destroy() {
	if p == nil {
		return
	}
	p.mu.Lock()
	defer p.mu.Unlock()
	if p.destroyed {
		return
	}
	if cap(p.raw) > 0 {
		subtleext.ClearBytes(p.raw[:cap(p.raw)])
	}
	p.raw = nil
	p.destroyed = true
}

// PSKResolver looks up raw pre-shared key bytes for an incoming server IK handshake.
// Returned slices are copied and immediately wiped by Handshake on every exit path.
type PSKResolver func(remoteStatic *StaticPublicKey, hint []byte) (psk []byte, err error)

// Config configures a CascadePQS v2 client or server Handshake.
type Config struct {
	Suite         Suite            // zero value defaults to Default() (0x21)
	LocalIdentity *Identity        // required static identity keypair
	RemoteStatic  *StaticPublicKey // Client: nil -> XX, non-nil -> IK. Server: optional client static pin
	PSK           *PSK             // nil -> NoPSK; non-nil -> PSK (mutually exclusive with PSKResolver)
	PSKResolver   PSKResolver      // optional server IK lookup (invoked outside Handshake.mu with resolving guard)
	PSKHint       []byte           // optional encrypted hint/ticket in client IK F1 (max 1024B)
	RequirePSK    bool             // server requires PSK (rejects config if both PSK and PSKResolver are nil)
	Context       []byte           // optional sid/h_0 domain context (max 255B)
	HeaderMask    bool             // optional QUIC-style CTR header masking (datagram mode only)
	ReplayWindow  int              // datagram anti-replay window (0 -> 128)
}
