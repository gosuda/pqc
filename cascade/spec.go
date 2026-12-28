// Package cascade implements CascadePQS, an experimental (v0) interactive post-quantum
// serial-cascaded session protocol supporting C-IK (1-RTT, 2-flight) and C-XX (2-RTT,
// 4-flight pure-KEM PQ mutual authentication) handshakes, 30-byte GPCT transport framing,
// 128-packet anti-replay windows, unilateral symmetric rekey, and cascaded KEM ratcheting.
package cascade

import (
	"crypto"
	"crypto/ecdh"
	"crypto/hkdf"
	"crypto/rand"
	"crypto/sha512"
	"crypto/subtle"
	"encoding/binary"
	"hash"
	"sync"

	"gosuda.org/pqc"
	"gosuda.org/pqc/curve/x448"
	"gosuda.org/pqc/kem/mlkem"
)

const (
	// WireVersion is the CascadePQS wire format version.
	WireVersion uint8 = 0x01

	// PatternCIK is the 1-RTT, 2-flight known-responder-static handshake pattern.
	PatternCIK uint8 = 0x01
	// PatternCXX is the 2-RTT, 4-flight full pure-KEM PQ mutual-authentication pattern.
	PatternCXX uint8 = 0x02

	// SuiteX448MLKEM1024AEGIS256ID is the default CascadePQS suite ID (0xE101).
	SuiteX448MLKEM1024AEGIS256ID pqc.SuiteID = 0xE101
	// SuiteP384MLKEM1024AES256GCMID is the NIST/FIPS CascadePQS suite ID (0xE102).
	SuiteP384MLKEM1024AES256GCMID pqc.SuiteID = 0xE102

	// CustomSuiteIDMin and CustomSuiteIDMax bound caller-defined 3-stage CascadePQS suite IDs.
	CustomSuiteIDMin pqc.SuiteID = 0xE800
	CustomSuiteIDMax pqc.SuiteID = 0xEFFF

	// HandshakeHeaderSize is the 10-byte GPCP handshake flight header size.
	HandshakeHeaderSize = 10
	// StaticKeyHeaderSize is the 8-byte GPCS static key header size.
	StaticKeyHeaderSize = 8
	// StaticPrivateKeySize is the uniform 40-byte GPCS master-seed private key size.
	StaticPrivateKeySize = StaticKeyHeaderSize + 32
	// TransportHeaderSize is the 30-byte GPCT transport frame header size.
	TransportHeaderSize = 30

	staticKeyKindPrivate uint8 = 0x01
	staticKeyKindPublic  uint8 = 0x02

	// FrameData carries authenticated application payload bytes.
	FrameData uint8 = 0x01
	// FrameSymRekey rotates the sender's directional transport key unilaterally.
	FrameSymRekey uint8 = 0x02
	// FrameKEMRatchetInit carries fresh ephemeral public keys to initiate a cascaded KEM ratchet.
	FrameKEMRatchetInit uint8 = 0x03
	// FrameKEMRatchetResp carries the cascaded ratchet encapsulation to advance both directions.
	FrameKEMRatchetResp uint8 = 0x04
)

// StageKEM describes a pluggable post-quantum KEM stage (Stage 1 or Stage 2) for CascadePQS.
type StageKEM struct {
	Name              string
	SeedSize          int
	PublicKeySize     int
	CiphertextSize    int
	SharedKeySize     int
	GenerateKey       func() (pk []byte, sk any, err error)
	DeriveKeyPair     func(seed []byte) (pk []byte, sk any, err error)
	ValidatePublicKey func(pk []byte) error
	DestroyKey        func(sk any)
	Encapsulate       func(pk []byte) (ss, ct []byte, err error)
	Decapsulate       func(sk any, ct []byte) (ss []byte, err error)
}

func (st StageKEM) valid() bool {
	return st.validSizes() && st.validFuncs()
}

func (st StageKEM) validSizes() bool {
	return st.Name != "" && st.SeedSize >= 32 && st.PublicKeySize > 0 &&
		st.CiphertextSize > 0 && st.SharedKeySize >= 32
}

func (st StageKEM) validFuncs() bool {
	return st.GenerateKey != nil && st.DeriveKeyPair != nil && st.ValidatePublicKey != nil &&
		st.DestroyKey != nil && st.Encapsulate != nil && st.Decapsulate != nil
}

// Suite defines a validated 2-stage or 3-stage CascadePQS cryptographic profile.
type Suite struct {
	id        pqc.SuiteID
	name      string
	classical pqc.ClassicalKEMID
	aead      pqc.AEADID
	stages    []StageKEM
}

func mlkem1024StageKEM() StageKEM {
	params := mlkem.MLKEM1024()
	return StageKEM{
		Name:           params.String(),
		SeedSize:       mlkem.SeedSize,
		PublicKeySize:  params.PublicKeySize(),
		CiphertextSize: params.CiphertextSize(),
		SharedKeySize:  params.SharedKeySize(),
		GenerateKey: func() ([]byte, any, error) {
			sk, err := mlkem.GenerateKey(params)
			if err != nil {
				return nil, nil, err
			}
			return sk.PublicKey().Bytes(), sk, nil
		},
		DeriveKeyPair: func(seed []byte) ([]byte, any, error) {
			sk, err := mlkem.NewPrivateKey(params, seed)
			if err != nil {
				return nil, nil, err
			}
			return sk.PublicKey().Bytes(), sk, nil
		},
		ValidatePublicKey: func(pk []byte) error {
			_, err := mlkem.NewPublicKey(params, pk)
			return err
		},
		DestroyKey: func(sk any) {
			if k, ok := sk.(*mlkem.PrivateKey); ok {
				k.Destroy()
			}
		},
		Encapsulate: func(pk []byte) ([]byte, []byte, error) {
			pub, err := mlkem.NewPublicKey(params, pk)
			if err != nil {
				return nil, nil, err
			}
			ss, ct := pub.Encapsulate()
			return ss, ct, nil
		},
		Decapsulate: func(sk any, ct []byte) ([]byte, error) {
			k, ok := sk.(*mlkem.PrivateKey)
			if !ok {
				return nil, pqc.ErrInvalidKey
			}
			return k.Decapsulate(ct)
		},
	}
}

// SuiteX448MLKEM1024AEGIS256 returns the default 2-stage CascadePQS suite (0xE101).
func SuiteX448MLKEM1024AEGIS256() Suite {
	return Suite{
		id:        SuiteX448MLKEM1024AEGIS256ID,
		name:      "CascadePQS-X448-MLKEM1024-AEGIS256-CMT",
		classical: pqc.ClassicalKEMX448,
		aead:      pqc.AEADAEGIS256CMT,
		stages:    []StageKEM{mlkem1024StageKEM()},
	}
}

// SuiteP384MLKEM1024AES256GCM returns the NIST/FIPS 2-stage CascadePQS suite (0xE102).
func SuiteP384MLKEM1024AES256GCM() Suite {
	return Suite{
		id:        SuiteP384MLKEM1024AES256GCMID,
		name:      "CascadePQS-P384-MLKEM1024-AES256GCM-CTX",
		classical: pqc.ClassicalKEMP384,
		aead:      pqc.AEADAES256GCMCTX,
		stages:    []StageKEM{mlkem1024StageKEM()},
	}
}

// NewThreeStageSuite composes a custom 3-stage CascadePQS suite (e.g., X448 -> ML-KEM-1024 -> HQC-5)
// under a caller-chosen SuiteID in the custom range 0xE800..0xEFFF.
func NewThreeStageSuite(id pqc.SuiteID, outer Suite, stage2 StageKEM) (Suite, error) {
	if id < CustomSuiteIDMin || id > CustomSuiteIDMax {
		return Suite{}, pqc.ErrInvalidInput
	}
	if !outer.valid() || len(outer.stages) != 1 {
		return Suite{}, pqc.ErrUnsupportedSuite
	}
	if !stage2.valid() {
		return Suite{}, pqc.ErrInvalidInput
	}
	stages := []StageKEM{outer.stages[0], stage2}
	return Suite{
		id:        id,
		name:      outer.name + "-" + stage2.Name,
		classical: outer.classical,
		aead:      outer.aead,
		stages:    stages,
	}, nil
}

func (s Suite) valid() bool {
	if s.id == 0 || (len(s.stages) != 1 && len(s.stages) != 2) {
		return false
	}
	if s.classical != pqc.ClassicalKEMX448 && s.classical != pqc.ClassicalKEMP384 {
		return false
	}
	if _, err := aeadTagSize(s.aead); err != nil {
		return false
	}
	for _, st := range s.stages {
		if !st.valid() {
			return false
		}
	}
	return true
}

func (s Suite) clone() Suite {
	cp := s
	cp.stages = append([]StageKEM(nil), s.stages...)
	return cp
}

// ID returns the 16-bit SuiteID of s.
func (s Suite) ID() pqc.SuiteID { return s.id }

// Name returns the canonical suite name, or "cascade-invalid" for zero/invalid suites.
func (s Suite) Name() string {
	if !s.valid() {
		return "cascade-invalid"
	}
	return s.name
}

// StageCount returns the number of cascaded KEM stages (2 or 3), or 0 if invalid.
func (s Suite) StageCount() int {
	if !s.valid() {
		return 0
	}
	return 1 + len(s.stages)
}

// FrameOverhead returns the exact byte overhead of a GPCT transport frame (62B AEGIS-256-CMT, 78B AES-256-GCM-CTX),
// or 0 for zero/invalid suites.
func (s Suite) FrameOverhead() int {
	if !s.valid() {
		return 0
	}
	tagSz, err := aeadTagSize(s.aead)
	if err != nil {
		return 0
	}
	return TransportHeaderSize + tagSz
}

func (s Suite) stageNames() []string {
	out := make([]string, 0, 1+len(s.stages))
	out = append(out, s.classical.String())
	for _, st := range s.stages {
		out = append(out, st.Name)
	}
	return out
}

func (s Suite) publicKeyRawSize() int {
	n := s.classical.PublicKeySize()
	for _, st := range s.stages {
		n += st.PublicKeySize
	}
	return n
}

func (s Suite) pqPublicKeyRawSize() int {
	n := 0
	for _, st := range s.stages {
		n += st.PublicKeySize
	}
	return n
}

// StaticPublicKey is an immutable CascadePQS static public key carrying all stage public keys.
type StaticPublicKey struct {
	suite    Suite
	raw      []byte
	pk0      []byte
	x448PK   *x448.PublicKey
	ecdhPK   *ecdh.PublicKey
	stagePKs [][]byte
}

func parseRawStaticPublicKey(s Suite, raw []byte) (*StaticPublicKey, error) {
	if !s.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	if len(raw) != s.publicKeyRawSize() {
		return nil, pqc.ErrInvalidKey
	}
	buf := make([]byte, len(raw))
	copy(buf, raw)
	pk0Len := s.classical.PublicKeySize()
	pk := &StaticPublicKey{
		suite:    s.clone(),
		raw:      buf,
		pk0:      buf[:pk0Len],
		stagePKs: make([][]byte, len(s.stages)),
	}
	switch s.classical {
	case pqc.ClassicalKEMX448:
		xpk, err := x448.NewPublicKey(pk.pk0)
		if err != nil {
			return nil, pqc.ErrInvalidKey
		}
		pk.x448PK = xpk
	case pqc.ClassicalKEMP384:
		epk, err := ecdh.P384().NewPublicKey(pk.pk0)
		if err != nil {
			return nil, pqc.ErrInvalidKey
		}
		pk.ecdhPK = epk
	default:
		return nil, pqc.ErrUnsupportedSuite
	}
	off := pk0Len
	for i, st := range s.stages {
		end := off + st.PublicKeySize
		stagePK := buf[off:end]
		if err := st.ValidatePublicKey(stagePK); err != nil {
			return nil, pqc.ErrInvalidKey
		}
		pk.stagePKs[i] = stagePK
		off = end
	}
	return pk, nil
}

// ParseStaticPublicKey parses a GPCS-encoded StaticPublicKey for suite s.
func ParseStaticPublicKey(s Suite, encoded []byte) (*StaticPublicKey, error) {
	if !s.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	raw, err := decodeGPCSHeader(encoded, staticKeyKindPublic, s.id)
	if err != nil {
		return nil, err
	}
	return parseRawStaticPublicKey(s, raw)
}

// SuiteID returns the SuiteID bound to pk.
func (pk *StaticPublicKey) SuiteID() pqc.SuiteID {
	if pk == nil {
		return 0
	}
	return pk.suite.id
}

// MarshalBinary encodes pk in GPCS tagged binary format.
func (pk *StaticPublicKey) MarshalBinary() ([]byte, error) {
	return pk.AppendBinary(nil)
}

// AppendBinary appends the GPCS tagged binary encoding of pk to dst.
func (pk *StaticPublicKey) AppendBinary(dst []byte) ([]byte, error) {
	if pk == nil || !pk.suite.valid() || len(pk.raw) == 0 {
		return nil, pqc.ErrInvalidKey
	}
	hdr := encodeGPCSHeader(staticKeyKindPublic, pk.suite.id)
	dst = append(dst, hdr[:]...)
	return append(dst, pk.raw...), nil
}

// Equal reports whether x is a StaticPublicKey with identical SuiteID and bytes.
func (pk *StaticPublicKey) Equal(x crypto.PublicKey) bool {
	other, ok := x.(*StaticPublicKey)
	if !ok || pk == nil || other == nil || !pk.suite.valid() || pk.suite.id != other.suite.id {
		return false
	}
	return subtle.ConstantTimeCompare(pk.raw, other.raw) == 1
}

// StaticKeyPair holds a 32-byte master seed and expanded static stage private keys for CascadePQS.
type StaticKeyPair struct {
	mu sync.RWMutex
	// +checklocks:mu
	destroyed bool
	suite     Suite
	// +checklocks:mu
	masterSeed [32]byte
	// +checklocks:mu
	x448SK *x448.PrivateKey
	// +checklocks:mu
	ecdhSK *ecdh.PrivateKey
	// +checklocks:mu
	stageSKs []any            // zeroize:callback-destroy
	pub      *StaticPublicKey // zeroize:public
}

// GenerateStaticKeyPair generates a fresh 32-byte master seed and expands all static stage keys.
func GenerateStaticKeyPair(s Suite) (*StaticKeyPair, error) {
	if !s.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	var seed [32]byte
	_, _ = rand.Read(seed[:])
	kp, err := expandStaticKeyPair(s, seed[:])
	pqc.ClearBytes(seed[:])
	return kp, err
}

// ParseStaticKeyPair parses a 40-byte GPCS master-seed StaticKeyPair for suite s.
func ParseStaticKeyPair(s Suite, encoded []byte) (*StaticKeyPair, error) {
	if !s.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	raw, err := decodeGPCSHeader(encoded, staticKeyKindPrivate, s.id)
	if err != nil {
		return nil, err
	}
	if len(raw) != 32 {
		return nil, pqc.ErrInvalidKey
	}
	return expandStaticKeyPair(s, raw)
}

func deriveClassicalStaticKey(s Suite, masterSeed []byte) (*x448.PrivateKey, *ecdh.PrivateKey, []byte, error) {
	seed0 := deriveStaticStageSeed(uint16(s.id), 0, s.classical.String(), masterSeed, s.classical.SeedSize())
	defer pqc.ClearBytes(seed0)

	switch s.classical {
	case pqc.ClassicalKEMX448:
		xsk, err := x448.NewPrivateKey(seed0)
		if err != nil {
			return nil, nil, nil, pqc.ErrInvalidKey
		}
		return xsk, nil, xsk.PublicKey().Bytes(), nil
	case pqc.ClassicalKEMP384:
		esk, err := deriveP384KeyPair(seed0)
		if err != nil {
			return nil, nil, nil, pqc.ErrInvalidKey
		}
		return nil, esk, esk.PublicKey().Bytes(), nil
	default:
		return nil, nil, nil, pqc.ErrUnsupportedSuite
	}
}

func expandStaticKeyPair(s Suite, masterSeed []byte) (*StaticKeyPair, error) {
	kp := &StaticKeyPair{
		suite:    s.clone(),
		stageSKs: make([]any, len(s.stages)),
	}
	copy(kp.masterSeed[:], masterSeed)

	xsk, esk, pk0, err := deriveClassicalStaticKey(s, kp.masterSeed[:])
	if err != nil {
		kp.Destroy()
		return nil, err
	}
	kp.x448SK = xsk
	kp.ecdhSK = esk

	rawPK := make([]byte, 0, s.publicKeyRawSize())
	rawPK = append(rawPK, pk0...)
	for i, st := range s.stages {
		stSeed := deriveStaticStageSeed(uint16(s.id), uint8(i+1), st.Name, kp.masterSeed[:], st.SeedSize)
		stPK, stSK, err := st.DeriveKeyPair(stSeed)
		pqc.ClearBytes(stSeed)
		if err != nil || len(stPK) != st.PublicKeySize {
			if stSK != nil {
				st.DestroyKey(stSK)
			}
			kp.Destroy()
			return nil, pqc.ErrInvalidKey
		}
		kp.stageSKs[i] = stSK
		rawPK = append(rawPK, stPK...)
	}

	pub, err := parseRawStaticPublicKey(s, rawPK)
	if err != nil {
		kp.Destroy()
		return nil, pqc.ErrInvalidKey
	}
	kp.pub = pub
	return kp, nil
}

// PublicKey returns the immutable StaticPublicKey corresponding to kp.
func (kp *StaticKeyPair) PublicKey() *StaticPublicKey {
	if kp == nil {
		return nil
	}
	return kp.pub
}

// SuiteID returns the SuiteID bound to kp.
func (kp *StaticKeyPair) SuiteID() pqc.SuiteID {
	if kp == nil {
		return 0
	}
	return kp.suite.id
}

// MarshalBinary encodes kp in uniform 40-byte GPCS master-seed format.
func (kp *StaticKeyPair) MarshalBinary() ([]byte, error) {
	return kp.AppendBinary(nil)
}

// AppendBinary appends the 40-byte GPCS master-seed encoding of kp to dst.
func (kp *StaticKeyPair) AppendBinary(dst []byte) ([]byte, error) {
	if kp == nil || !kp.suite.valid() {
		return nil, pqc.ErrInvalidKey
	}
	kp.mu.RLock()
	defer kp.mu.RUnlock()
	if kp.destroyed {
		return nil, pqc.ErrKeyDestroyed
	}
	hdr := encodeGPCSHeader(staticKeyKindPrivate, kp.suite.id)
	dst = append(dst, hdr[:]...)
	return append(dst, kp.masterSeed[:]...), nil
}

// Destroy wipes master seed and all expanded stage private keys from kp.
func (kp *StaticKeyPair) Destroy() {
	if kp == nil {
		return
	}
	kp.mu.Lock()
	defer kp.mu.Unlock()
	if kp.destroyed {
		return
	}
	pqc.ClearBytes(kp.masterSeed[:])
	if kp.x448SK != nil {
		kp.x448SK.Destroy()
		kp.x448SK = nil
	}
	kp.ecdhSK = nil
	for i, sk := range kp.stageSKs {
		if sk != nil && i < len(kp.suite.stages) {
			kp.suite.stages[i].DestroyKey(sk) // zeroize:callback-destroy
		}
		kp.stageSKs[i] = nil
	}
	kp.stageSKs = nil
	kp.destroyed = true
}

func (kp *StaticKeyPair) snapshotSeed() (pqc.SuiteID, [32]byte, bool) {
	var seed [32]byte
	kp.mu.RLock()
	defer kp.mu.RUnlock()
	if kp.destroyed || !kp.suite.valid() {
		return 0, seed, false
	}
	return kp.suite.id, kp.masterSeed, true
}

// Equal reports whether x is a StaticKeyPair with identical SuiteID and master seed.
func (kp *StaticKeyPair) Equal(x crypto.PrivateKey) bool {
	other, ok := x.(*StaticKeyPair)
	if !ok || kp == nil || other == nil {
		return false
	}
	if kp == other {
		_, s, alive := kp.snapshotSeed()
		pqc.ClearBytes(s[:])
		return alive
	}
	idA, seedA, okA := kp.snapshotSeed()
	defer pqc.ClearBytes(seedA[:])
	idB, seedB, okB := other.snapshotSeed()
	defer pqc.ClearBytes(seedB[:])
	if !okA || !okB || idA != idB {
		return false
	}
	return subtle.ConstantTimeCompare(seedA[:], seedB[:]) == 1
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
	return nil
}

func encodeGPCSHeader(kind uint8, suiteID pqc.SuiteID) [StaticKeyHeaderSize]byte {
	var h [StaticKeyHeaderSize]byte
	h[0], h[1], h[2], h[3] = 'G', 'P', 'C', 'S'
	h[4] = WireVersion
	h[5] = kind
	binary.BigEndian.PutUint16(h[6:8], uint16(suiteID))
	return h
}

func decodeGPCSHeader(b []byte, wantKind uint8, wantSuite pqc.SuiteID) ([]byte, error) {
	if len(b) < StaticKeyHeaderSize || b[0] != 'G' || b[1] != 'P' || b[2] != 'C' || b[3] != 'S' || b[4] != WireVersion {
		return nil, pqc.ErrInvalidKey
	}
	if b[5] != wantKind {
		return nil, pqc.ErrInvalidKey
	}
	gotSuite := pqc.SuiteID(binary.BigEndian.Uint16(b[6:8]))
	if gotSuite != wantSuite {
		return nil, pqc.ErrSuiteMismatch
	}
	return b[StaticKeyHeaderSize:], nil
}

func encodeGPCPHeader(pattern uint8, suiteID pqc.SuiteID, flight uint8) [HandshakeHeaderSize]byte {
	var h [HandshakeHeaderSize]byte
	h[0], h[1], h[2], h[3] = 'G', 'P', 'C', 'P'
	h[4] = WireVersion
	h[5] = pattern
	binary.BigEndian.PutUint16(h[6:8], uint16(suiteID))
	h[8] = flight
	return h
}

func validateGPCPHeader(b []byte, wantPattern uint8, wantSuite pqc.SuiteID, wantFlight uint8) error {
	if len(b) < HandshakeHeaderSize || string(b[:4]) != "GPCP" {
		return pqc.ErrOpenFailed
	}
	if b[4] != WireVersion {
		return pqc.ErrUnsupportedSuite
	}
	gotSuite := pqc.SuiteID(binary.BigEndian.Uint16(b[6:8]))
	if gotSuite != wantSuite {
		return pqc.ErrSuiteMismatch
	}
	if b[5] != wantPattern || b[8] != wantFlight || b[9] != 0 {
		return pqc.ErrOpenFailed
	}
	return nil
}

// deriveP384KeyPair implements RFC 9180 Section 7.1.3 DeriveKeyPair for DHKEM(P-384, HKDF-SHA384).
func deriveP384KeyPair(ikm []byte) (*ecdh.PrivateKey, error) {
	const (
		versionLabel = "HPKE-v1"
		prkLabel     = "dkp_prk"
		candLabel    = "candidate"
		nsk          = 48
	)
	suiteID := [5]byte{'K', 'E', 'M', 0x00, 0x11}
	labeledIKM := make([]byte, 0, len(versionLabel)+len(suiteID)+len(prkLabel)+len(ikm))
	labeledIKM = append(labeledIKM, versionLabel...)
	labeledIKM = append(labeledIKM, suiteID[:]...)
	labeledIKM = append(labeledIKM, prkLabel...)
	labeledIKM = append(labeledIKM, ikm...)

	var hFunc func() hash.Hash = sha512.New384
	dkpPRK, err := hkdf.Extract(hFunc, labeledIKM, nil)
	pqc.ClearBytes(labeledIKM)
	if err != nil {
		return nil, pqc.ErrInvalidKey
	}
	defer pqc.ClearBytes(dkpPRK)

	var infoBuf [2 + len(versionLabel) + 5 + len(candLabel) + 1]byte
	binary.BigEndian.PutUint16(infoBuf[0:2], nsk)
	off := 2
	off += copy(infoBuf[off:], versionLabel)
	off += copy(infoBuf[off:], suiteID[:])
	off += copy(infoBuf[off:], candLabel)

	for counter := range 256 {
		infoBuf[off] = byte(counter)
		cand, err := hkdf.Expand(hFunc, dkpPRK, string(infoBuf[:]), nsk)
		if err != nil {
			return nil, pqc.ErrInvalidKey
		}
		sk, err := ecdh.P384().NewPrivateKey(cand)
		pqc.ClearBytes(cand)
		if err == nil {
			return sk, nil
		}
	}
	return nil, pqc.ErrInvalidKey
}

type classicalEph struct {
	x448SK *x448.PrivateKey
	ecdhSK *ecdh.PrivateKey
	pk     []byte // zeroize:public
}

func validateClassicalPublicKey(c pqc.ClassicalKEMID, pk []byte) error {
	switch c {
	case pqc.ClassicalKEMX448:
		_, err := x448.NewPublicKey(pk)
		return err
	case pqc.ClassicalKEMP384:
		_, err := ecdh.P384().NewPublicKey(pk)
		return err
	default:
		return pqc.ErrUnsupportedSuite
	}
}

func generateClassicalEph(c pqc.ClassicalKEMID) (classicalEph, error) {
	switch c {
	case pqc.ClassicalKEMX448:
		sk, err := x448.GenerateKey()
		if err != nil {
			return classicalEph{}, err
		}
		return classicalEph{x448SK: sk, pk: sk.PublicKey().Bytes()}, nil
	case pqc.ClassicalKEMP384:
		sk, err := ecdh.P384().GenerateKey(rand.Reader)
		if err != nil {
			return classicalEph{}, err
		}
		return classicalEph{ecdhSK: sk, pk: sk.PublicKey().Bytes()}, nil
	default:
		return classicalEph{}, pqc.ErrUnsupportedSuite
	}
}

func (e *classicalEph) dh(c pqc.ClassicalKEMID, remotePK []byte) ([]byte, error) {
	switch c {
	case pqc.ClassicalKEMX448:
		peer, err := x448.NewPublicKey(remotePK)
		if err != nil {
			return nil, pqc.ErrOpenFailed
		}
		ss, err := e.x448SK.ECDH(peer)
		if err != nil {
			return nil, pqc.ErrOpenFailed
		}
		return ss, nil
	case pqc.ClassicalKEMP384:
		peer, err := ecdh.P384().NewPublicKey(remotePK)
		if err != nil {
			return nil, pqc.ErrOpenFailed
		}
		ss, err := e.ecdhSK.ECDH(peer)
		if err != nil {
			return nil, pqc.ErrOpenFailed
		}
		return ss, nil
	default:
		return nil, pqc.ErrUnsupportedSuite
	}
}

func (e *classicalEph) destroy() {
	if e.x448SK != nil {
		e.x448SK.Destroy()
		e.x448SK = nil
	}
	e.ecdhSK = nil
}

func (kp *StaticKeyPair) dhClassical(remotePK []byte) ([]byte, error) {
	kp.mu.RLock()
	defer kp.mu.RUnlock()
	if kp.destroyed {
		return nil, pqc.ErrKeyDestroyed
	}
	switch kp.suite.classical {
	case pqc.ClassicalKEMX448:
		peer, err := x448.NewPublicKey(remotePK)
		if err != nil {
			return nil, pqc.ErrOpenFailed
		}
		ss, err := kp.x448SK.ECDH(peer)
		if err != nil {
			return nil, pqc.ErrOpenFailed
		}
		return ss, nil
	case pqc.ClassicalKEMP384:
		peer, err := ecdh.P384().NewPublicKey(remotePK)
		if err != nil {
			return nil, pqc.ErrOpenFailed
		}
		ss, err := kp.ecdhSK.ECDH(peer)
		if err != nil {
			return nil, pqc.ErrOpenFailed
		}
		return ss, nil
	default:
		return nil, pqc.ErrUnsupportedSuite
	}
}

func (kp *StaticKeyPair) decapStage(idx int, ct []byte) ([]byte, error) {
	kp.mu.RLock()
	defer kp.mu.RUnlock()
	if kp.destroyed {
		return nil, pqc.ErrKeyDestroyed
	}
	return kp.suite.stages[idx].Decapsulate(kp.stageSKs[idx], ct)
}
