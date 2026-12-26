// Package session implements the experimental PQNoise interactive session protocol
// (PQIK and PQXX handshakes, CMT-4 transport encryption, symmetric/asymmetric KEM ratchets,
// and sliding anti-replay windows) specified in docs/session-spec.md.
package session

import (
	"crypto"
	"crypto/subtle"
	"encoding/binary"
	"runtime"
	"sync"

	"gosuda.org/pqc"
	"gosuda.org/pqc/kem/hybrid/xwing"
	"gosuda.org/pqc/kem/mlkem"
)

// Experimental session SuiteIDs (provisional 0xE000-0xEFFF range, FlagProvisionalSpec mandatory).
const (
	SuiteXWingAES256GCMCTXID    pqc.SuiteID = 0xE001
	SuiteMLKEM768AES256GCMCTXID pqc.SuiteID = 0xE002
)

// Pattern identifies a PQNoise handshake pattern.
type Pattern uint8

const (
	// PatternPQIK is a 1-RTT mutual-auth handshake with a pre-known responder static key.
	PatternPQIK Pattern = 0x01
	// PatternPQXX is a 2-RTT mutual-auth handshake without pre-known static keys.
	PatternPQXX Pattern = 0x02
)

func (p Pattern) name() (string, bool) {
	switch p {
	case PatternPQIK:
		return "PQIK", true
	case PatternPQXX:
		return "PQXX", true
	default:
		return "", false
	}
}

// FrameType identifies a transport session frame.
type FrameType uint8

const (
	FrameData           FrameType = 0x10
	FrameRekeySym       FrameType = 0x11
	FrameKEMRatchetReq  FrameType = 0x12
	FrameKEMRatchetResp FrameType = 0x13
)

const (
	fixedHeaderSize     = 9
	handshakeSubHdrSize = 6
	handshakeHdrSize    = fixedHeaderSize + handshakeSubHdrSize
	transportSubHdrSize = 21
	transportHdrSize    = fixedHeaderSize + transportSubHdrSize

	maxHandshakePayload = 64 << 10
	maxTransportPayload = 1 << 20

	// DefaultMaxMessagesPerEpoch triggers NeedsRatchet after 2^20 messages in one epoch.
	DefaultMaxMessagesPerEpoch uint64 = 1 << 20
	// DefaultMaxBytesPerEpoch triggers NeedsRatchet after 1 GiB encrypted in one epoch.
	DefaultMaxBytesPerEpoch uint64 = 1 << 30
	// HardMaxMessagesPerEpoch is the non-overridable AES-256-GCM per-epoch counter ceiling.
	HardMaxMessagesPerEpoch uint64 = 1 << 30
	// DefaultReplayWindow is the default 128-message out-of-order anti-replay window.
	DefaultReplayWindow uint64 = 128
	// MaxReplayWindow is the maximum supported sliding anti-replay window size.
	MaxReplayWindow uint64 = 128
)

const (
	domProtoPrefix = "gosuda.pqc.session.v1."
	domHash        = "gosuda.pqc.session.v1.hash"
	domMixKey      = "gosuda.pqc.session.v1.mixkey"
	domSplit       = "gosuda.pqc.session.v1.split"
	domSymRekey    = "gosuda.pqc.session.v1.symrekey"
	domKEMRatchet  = "gosuda.pqc.session.v1.kemratchet"
	domCTXTag      = "gosuda.pqc.session.v1.aesgcm.ctx"
)

type kemBackend interface {
	generate() (kemPrivateKey, error)
	parsePublic(b []byte) (kemPublicKey, error)
	pkSize() int
	ctSize() int
}

type kemPublicKey interface {
	bytes() []byte
	encapsulate() (ss, ct []byte)
}

type kemPrivateKey interface {
	public() kemPublicKey
	decapsulate(ct []byte) ([]byte, error)
	destroy()
}

// Suite selects the KEM and CMT-4 AEAD profile for a PQNoise session.
type Suite struct {
	id   pqc.SuiteID
	name string
	kem  kemBackend
}

// SuiteXWingAES256GCMCTX returns suite 0xE001 (X-Wing + SHAKE256 + AES-256-GCM-CTX).
func SuiteXWingAES256GCMCTX() Suite {
	return Suite{
		id:   SuiteXWingAES256GCMCTXID,
		name: "PQSession-XWing-SHAKE256-AES256GCM-CTX",
		kem:  xwingBackend{},
	}
}

// SuiteMLKEM768AES256GCMCTX returns suite 0xE002 (ML-KEM-768 + SHAKE256 + AES-256-GCM-CTX).
func SuiteMLKEM768AES256GCMCTX() Suite {
	return Suite{
		id:   SuiteMLKEM768AES256GCMCTXID,
		name: "PQSession-MLKEM768-SHAKE256-AES256GCM-CTX",
		kem:  mlkem768Backend{},
	}
}

// ID returns the provisional SuiteID for s.
func (s Suite) ID() pqc.SuiteID { return s.id }

// Name returns the canonical protocol suite name.
func (s Suite) Name() string { return s.name }

func (s Suite) valid() bool { return s.id != 0 && s.kem != nil }

// RatchetConfig configures automatic ratchet thresholds and replay window size.
type RatchetConfig struct {
	MaxMessagesPerEpoch uint64
	MaxBytesPerEpoch    uint64
	ReplayWindow        uint64
}

func resolveRatchetConfig(cfg *RatchetConfig) (RatchetConfig, error) {
	out := RatchetConfig{
		MaxMessagesPerEpoch: DefaultMaxMessagesPerEpoch,
		MaxBytesPerEpoch:    DefaultMaxBytesPerEpoch,
		ReplayWindow:        DefaultReplayWindow,
	}
	if cfg == nil {
		return out, nil
	}
	if cfg.MaxMessagesPerEpoch != 0 {
		if cfg.MaxMessagesPerEpoch > HardMaxMessagesPerEpoch {
			return RatchetConfig{}, pqc.ErrInvalidInput
		}
		out.MaxMessagesPerEpoch = cfg.MaxMessagesPerEpoch
	}
	if cfg.MaxBytesPerEpoch != 0 {
		out.MaxBytesPerEpoch = cfg.MaxBytesPerEpoch
	}
	if cfg.ReplayWindow != 0 {
		if cfg.ReplayWindow > MaxReplayWindow {
			return RatchetConfig{}, pqc.ErrInvalidInput
		}
		out.ReplayWindow = cfg.ReplayWindow
	}
	return out, nil
}

// StaticPublicKey is an immutable peer static KEM public key bound to a session Suite.
type StaticPublicKey struct {
	suite Suite
	raw   kemPublicKey
	enc   []byte
}

// ParseStaticPublicKey validates and parses raw bytes as a StaticPublicKey for suite s.
func ParseStaticPublicKey(s Suite, raw []byte) (*StaticPublicKey, error) {
	if !s.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	if len(raw) != s.kem.pkSize() {
		return nil, pqc.ErrInvalidKey
	}
	pk, err := s.kem.parsePublic(raw)
	if err != nil {
		return nil, pqc.ErrInvalidKey
	}
	cp := append([]byte(nil), raw...)
	return &StaticPublicKey{suite: s, raw: pk, enc: cp}, nil
}

// Suite returns the Suite bound to pk.
func (pk *StaticPublicKey) Suite() Suite {
	if pk == nil {
		return Suite{}
	}
	return pk.suite
}

// Bytes returns a fresh copy of pk's raw KEM public key encoding.
func (pk *StaticPublicKey) Bytes() []byte {
	if pk == nil || !pk.suite.valid() || pk.raw == nil {
		return nil
	}
	return append([]byte(nil), pk.enc...)
}

// Equal reports whether x is a StaticPublicKey with the same suite and key bytes.
func (pk *StaticPublicKey) Equal(x crypto.PublicKey) bool {
	other, ok := x.(*StaticPublicKey)
	if !ok || pk == nil || other == nil || !pk.suite.valid() || pk.raw == nil || other.raw == nil {
		return false
	}
	if pk.suite.id != other.suite.id {
		return false
	}
	return subtle.ConstantTimeCompare(pk.enc, other.enc) == 1
}

// StaticKeyPair holds a long-term static KEM keypair for PQNoise handshakes.
type StaticKeyPair struct {
	mu sync.RWMutex
	// +checklocks:mu
	destroyed bool
	suite     Suite
	// +checklocks:mu
	priv kemPrivateKey
	pub  *StaticPublicKey
}

// GenerateStaticKey generates a fresh static KEM keypair for suite s.
func GenerateStaticKey(s Suite) (*StaticKeyPair, error) {
	if !s.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	priv, err := s.kem.generate()
	if err != nil {
		return nil, err
	}
	pubRaw := priv.public()
	pubBytes := pubRaw.bytes()
	return &StaticKeyPair{
		suite: s,
		priv:  priv,
		pub:   &StaticPublicKey{suite: s, raw: pubRaw, enc: pubBytes},
	}, nil
}

// Suite returns the Suite bound to kp.
func (kp *StaticKeyPair) Suite() Suite {
	if kp == nil {
		return Suite{}
	}
	return kp.suite
}

// PublicKey returns the immutable public key corresponding to kp.
func (kp *StaticKeyPair) PublicKey() *StaticPublicKey {
	if kp == nil {
		return nil
	}
	return kp.pub
}

// Destroy wipes secret key material from kp. Repeated calls are idempotent.
func (kp *StaticKeyPair) Destroy() {
	if kp == nil {
		return
	}
	kp.mu.Lock()
	defer kp.mu.Unlock()
	if kp.destroyed {
		return
	}
	if kp.priv != nil {
		kp.priv.destroy()
		kp.priv = nil
	}
	kp.destroyed = true
}

func (kp *StaticKeyPair) checkAlive() error {
	if kp == nil || !kp.suite.valid() {
		return pqc.ErrInvalidKey
	}
	kp.mu.RLock()
	defer kp.mu.RUnlock()
	if kp.destroyed {
		return pqc.ErrKeyDestroyed
	}
	if kp.priv == nil {
		return pqc.ErrInvalidKey
	}
	return nil
}

func (kp *StaticKeyPair) decapsulate(ct []byte) ([]byte, error) {
	if kp == nil || !kp.suite.valid() {
		return nil, pqc.ErrInvalidKey
	}
	kp.mu.RLock()
	defer kp.mu.RUnlock()
	if kp.destroyed {
		return nil, pqc.ErrKeyDestroyed
	}
	if kp.priv == nil {
		return nil, pqc.ErrInvalidKey
	}
	return kp.priv.decapsulate(ct)
}

func encodeFixedHeader(suiteID pqc.SuiteID) [fixedHeaderSize]byte {
	var fh [fixedHeaderSize]byte
	fh[0], fh[1], fh[2], fh[3] = 'G', 'P', 'Q', 'C'
	fh[4] = pqc.WireVersion
	fh[5] = byte(pqc.KindExpSession)
	binary.BigEndian.PutUint16(fh[6:8], uint16(suiteID))
	fh[8] = byte(pqc.FlagProvisionalSpec)
	return fh
}

func verifyFixedHeader(b []byte, wantSuite pqc.SuiteID) error {
	if len(b) < fixedHeaderSize || string(b[:4]) != "GPQC" {
		return pqc.ErrOpenFailed
	}
	if b[4] != pqc.WireVersion {
		return pqc.ErrUnsupportedSuite
	}
	if pqc.Kind(b[5]) != pqc.KindExpSession {
		return pqc.ErrOpenFailed
	}
	gotSuite := pqc.SuiteID(binary.BigEndian.Uint16(b[6:8]))
	if gotSuite != wantSuite {
		return pqc.ErrSuiteMismatch
	}
	if pqc.Flags(b[8]) != pqc.FlagProvisionalSpec {
		return pqc.ErrOpenFailed
	}
	return nil
}

//go:noinline
func clearBytes(b []byte) {
	clear(b)
	runtime.KeepAlive(b)
}

type xwingBackend struct{}

type xwingPub struct{ pk *xwing.PublicKey }

func (p xwingPub) bytes() []byte                { return p.pk.Bytes() }
func (p xwingPub) encapsulate() (ss, ct []byte) { return p.pk.Encapsulate() }

type xwingPriv struct{ sk *xwing.PrivateKey }

func (k xwingPriv) public() kemPublicKey                  { return xwingPub{pk: k.sk.PublicKey()} }
func (k xwingPriv) decapsulate(ct []byte) ([]byte, error) { return k.sk.Decapsulate(ct) }
func (k xwingPriv) destroy()                              { k.sk.Destroy() }

func (xwingBackend) generate() (kemPrivateKey, error) {
	sk, err := xwing.GenerateKey()
	if err != nil {
		return nil, err
	}
	return xwingPriv{sk: sk}, nil
}

func (xwingBackend) parsePublic(b []byte) (kemPublicKey, error) {
	pk, err := xwing.NewPublicKey(b)
	if err != nil {
		return nil, err
	}
	return xwingPub{pk: pk}, nil
}

func (xwingBackend) pkSize() int { return xwing.PublicKeySize }
func (xwingBackend) ctSize() int { return xwing.CiphertextSize }

type mlkem768Backend struct{}

type mlkem768Pub struct{ pk *mlkem.PublicKey }

func (p mlkem768Pub) bytes() []byte                { return p.pk.Bytes() }
func (p mlkem768Pub) encapsulate() (ss, ct []byte) { return p.pk.Encapsulate() }

type mlkem768Priv struct{ sk *mlkem.PrivateKey }

func (k mlkem768Priv) public() kemPublicKey                  { return mlkem768Pub{pk: k.sk.PublicKey()} }
func (k mlkem768Priv) decapsulate(ct []byte) ([]byte, error) { return k.sk.Decapsulate(ct) }
func (k mlkem768Priv) destroy()                              { k.sk.Destroy() }

func (mlkem768Backend) generate() (kemPrivateKey, error) {
	sk, err := mlkem.GenerateKey(mlkem.MLKEM768())
	if err != nil {
		return nil, err
	}
	return mlkem768Priv{sk: sk}, nil
}

func (mlkem768Backend) parsePublic(b []byte) (kemPublicKey, error) {
	pk, err := mlkem.NewPublicKey(mlkem.MLKEM768(), b)
	if err != nil {
		return nil, err
	}
	return mlkem768Pub{pk: pk}, nil
}

func (mlkem768Backend) pkSize() int { return mlkem.MLKEM768().PublicKeySize() }
func (mlkem768Backend) ctSize() int { return mlkem.MLKEM768().CiphertextSize() }
