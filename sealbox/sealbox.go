// Package sealbox provides anonymous-sender and pre-shared-key (PSK) authenticated
// post-quantum public-key encryption (single-shot and OAE2 STREAM) built on
// RFC 9370-inspired serial cascaded hybrid KEM envelopes and single-pass CMT-4 AEAD DEM.
package sealbox

import (
	"crypto"
	"crypto/rand"
	"crypto/subtle"
	"math"
	"sync"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/boxaead"
	"gosuda.org/pqc/internal/cascade"
	"gosuda.org/pqc/internal/slicealias"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/internal/wire"
	"gosuda.org/pqc/kem/mlkem"
)

const (
	// DefaultChunkSize is the default OAE2 STREAM plaintext chunk size (64 KiB).
	DefaultChunkSize = 64 * 1024
	// MinPSKSize is the minimum accepted pre-shared key length in bytes (256 bits).
	MinPSKSize = 32
)

// Suite represents a validated serial cascaded sealbox cryptographic suite.
type Suite struct {
	prof cascade.Profile
}

func builtInSuite(id pqc.SuiteID) Suite {
	spec, _ := pqc.LookupSuiteSpec(id)
	return Suite{
		prof: cascade.Profile{
			Spec:      spec,
			Classical: spec.ClassicalKEM,
			AEAD:      spec.AEAD,
			Stages:    []pqc.KEM{mlkem.MLKEM1024()},
		},
	}
}

// Default returns the default sealbox suite 0x31 (X448 -> ML-KEM-1024 -> AEGIS-256-CMT).
func Default() Suite { return builtInSuite(pqc.SuiteSealBoxX448MLKEM1024AEGIS256) }

// NIST returns the NIST-oriented sealbox suite 0x32 (P-521 -> ML-KEM-1024 -> XAES-256-GCM-CTX).
func NIST() Suite { return builtInSuite(pqc.SuiteSealBoxP521MLKEM1024XAES256GCM) }

// SuiteByID looks up a baseline serial cascaded sealbox suite (0x31 or 0x32) by SuiteID.
func SuiteByID(id pqc.SuiteID) (Suite, error) {
	switch id {
	case pqc.SuiteSealBoxX448MLKEM1024AEGIS256:
		return Default(), nil
	case pqc.SuiteSealBoxP521MLKEM1024XAES256GCM:
		return NIST(), nil
	default:
		return Suite{}, pqc.ErrUnsupportedSuite
	}
}

// NewCascadedSuite constructs a validated 2-stage or 3-stage serial cascaded sealbox Suite
// against the immutable root SuiteSpec table without any global registration.
func NewCascadedSuite(id pqc.SuiteID, stages ...pqc.KEM) (Suite, error) {
	spec, ok := pqc.LookupSuiteSpec(id)
	if !ok || spec.Family != pqc.FamilySealBox {
		return Suite{}, pqc.ErrUnsupportedSuite
	}
	prof := cascade.Profile{
		Spec:      spec,
		Classical: spec.ClassicalKEM,
		AEAD:      spec.AEAD,
		Stages:    append([]pqc.KEM(nil), stages...),
	}
	if err := cascade.ValidateProfile(prof); err != nil {
		return Suite{}, err
	}
	if !wire.MatchesKEMStages(spec, prof.Stages) {
		return Suite{}, pqc.ErrSuiteMismatch
	}
	return Suite{prof: prof}, nil
}

func (s Suite) valid() bool {
	return s.prof.Spec.ID != 0 && len(s.prof.Stages) > 0
}

// ID returns the 16-bit SuiteID of s.
func (s Suite) ID() pqc.SuiteID { return s.prof.Spec.ID }

// Name returns the canonical suite name, or "sealbox-invalid" for zero/invalid suites.
func (s Suite) Name() string {
	if !s.valid() {
		return "sealbox-invalid"
	}
	return s.prof.Spec.Name
}

// Spec returns the immutable SuiteSpec metadata for s.
func (s Suite) Spec() pqc.SuiteSpec { return s.prof.Spec }

// Security returns the security metadata for s, or a zero value for invalid suites.
func (s Suite) Security() pqc.Security {
	if !s.valid() {
		return pqc.Security{}
	}
	return s.prof.Spec.Security
}

// SealOverhead returns the exact byte overhead added by Seal/SealWithPSK, or 0 for invalid suites.
func (s Suite) SealOverhead() int {
	if !s.valid() {
		return 0
	}
	return wire.StartHeaderSize + s.prof.Spec.EncOrSaltSize + s.prof.Spec.TagSize
}

// GenerateKey generates a fresh sealbox recipient keypair for suite s.
func (s Suite) GenerateKey() (*PrivateKey, error) {
	if !s.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	raw, err := cascade.GeneratePrivateKey(s.prof)
	if err != nil {
		return nil, err
	}
	return &PrivateKey{
		suite: s,
		raw:   raw,
		pub:   &PublicKey{suite: s, raw: raw.PublicKey()},
	}, nil
}

// UnmarshalPublicKey parses a v3 KeyHeader-encoded sealbox public key for suite s.
func (s Suite) UnmarshalPublicKey(encoded []byte) (*PublicKey, error) {
	if !s.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	rawBytes, err := wire.DecodeKeyHeader(encoded, pqc.KeyKindSealPK, s.prof.Spec.ID)
	if err != nil {
		return nil, err
	}
	raw, err := cascade.ParsePublicKey(s.prof, rawBytes)
	if err != nil {
		return nil, err
	}
	return &PublicKey{suite: s, raw: raw}, nil
}

// UnmarshalPrivateKey parses a 34-byte v3 KeyHeader-encoded master-seed sealbox private key for suite s.
func (s Suite) UnmarshalPrivateKey(encoded []byte) (*PrivateKey, error) {
	if !s.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	rawBytes, err := wire.DecodeKeyHeader(encoded, pqc.KeyKindSealSK, s.prof.Spec.ID)
	if err != nil {
		return nil, err
	}
	raw, err := cascade.ExpandPrivateKey(s.prof, rawBytes)
	if err != nil {
		return nil, err
	}
	return &PrivateKey{
		suite: s,
		raw:   raw,
		pub:   &PublicKey{suite: s, raw: raw.PublicKey()},
	}, nil
}

// GenerateKey generates a fresh sealbox recipient keypair for the Default() suite (0x31).
func GenerateKey() (*PrivateKey, error) {
	return Default().GenerateKey()
}

// PSK holds a suite-agnostic pre-shared key (>= 32 bytes) for sealbox PSK modes
// with concurrent-safe Destroy.
type PSK struct {
	mu sync.RWMutex
	// +checklocks:mu
	destroyed bool
	// +checklocks:mu
	raw []byte
}

// GeneratePSK generates a fresh random 32-byte suite-agnostic PSK.
func GeneratePSK() (*PSK, error) {
	raw := make([]byte, MinPSKSize)
	_, _ = rand.Read(raw)
	return &PSK{raw: raw}, nil
}

// NewPSK copies raw into a new suite-agnostic PSK, rejecting inputs shorter than 32 bytes.
func NewPSK(raw []byte) (*PSK, error) {
	if len(raw) < MinPSKSize {
		return nil, pqc.ErrInvalidKey
	}
	cp := make([]byte, len(raw))
	copy(cp, raw)
	return &PSK{raw: cp}, nil
}

// Bytes returns a fresh copy of the raw PSK bytes, returning ErrInvalidKey if p is nil or invalid,
// or ErrKeyDestroyed if p has been destroyed.
func (p *PSK) Bytes() ([]byte, error) {
	return p.snapshot()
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
	if len(p.raw) < MinPSKSize {
		return nil, pqc.ErrInvalidKey
	}
	out := make([]byte, len(p.raw))
	copy(out, p.raw)
	return out, nil
}

// Equal reports whether other is a non-destroyed PSK with identical secret bytes.
func (p *PSK) Equal(other *PSK) bool {
	if p == nil || other == nil {
		return false
	}
	if p == other {
		p.mu.RLock()
		alive := !p.destroyed && len(p.raw) >= MinPSKSize
		p.mu.RUnlock()
		return alive
	}
	a, err := p.snapshot()
	if err != nil {
		return false
	}
	defer subtleext.ClearBytes(a)
	b, err := other.snapshot()
	if err != nil {
		return false
	}
	defer subtleext.ClearBytes(b)
	return subtle.ConstantTimeCompare(a, b) == 1
}

// Destroy wipes raw PSK bytes from p. Repeated calls are idempotent.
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

// PublicKey is an immutable recipient public key bound to a sealbox Suite.
type PublicKey struct {
	suite Suite
	raw   *cascade.PublicKey
}

// Suite returns the Suite bound to pk.
func (pk *PublicKey) Suite() Suite {
	if pk == nil {
		return Suite{}
	}
	return pk.suite
}

// SuiteID returns the SuiteID bound to pk.
func (pk *PublicKey) SuiteID() pqc.SuiteID {
	if pk == nil {
		return 0
	}
	return pk.suite.prof.Spec.ID
}

// Security returns the security metadata for pk's suite, or a zero value if pk is nil or invalid.
func (pk *PublicKey) Security() pqc.Security {
	if pk == nil {
		return pqc.Security{}
	}
	return pk.suite.Security()
}

// MarshalBinary encodes pk in v3 KeyHeader-tagged binary format (KeyKindSealPK = 0x2).
func (pk *PublicKey) MarshalBinary() ([]byte, error) {
	return pk.AppendBinary(nil)
}

// AppendBinary appends the v3 KeyHeader-tagged binary encoding of pk to dst.
func (pk *PublicKey) AppendBinary(dst []byte) ([]byte, error) {
	if pk == nil || !pk.suite.valid() || pk.raw == nil {
		return nil, pqc.ErrInvalidKey
	}
	hdr := wire.EncodeKeyHeader(wire.KeyHeader{
		Version: pqc.WireVersion,
		KeyKind: pqc.KeyKindSealPK,
		SuiteID: pk.suite.prof.Spec.ID,
	})
	dst = append(dst, hdr[:]...)
	return append(dst, pk.raw.Raw...), nil
}

// Equal reports whether x is a sealbox.PublicKey with identical SuiteID and key material.
func (pk *PublicKey) Equal(x crypto.PublicKey) bool {
	other, ok := x.(*PublicKey)
	if !ok || pk == nil || other == nil || pk.raw == nil || other.raw == nil {
		return false
	}
	return pk.suite.prof.Spec.ID == other.suite.prof.Spec.ID && pk.raw.Equal(other.raw)
}

func checkAppendAlias(dst []byte, needed int, in, aad []byte) error {
	if len(dst) > math.MaxInt-needed {
		return pqc.ErrMessageTooLarge
	}
	if outRegion, willReuse := slicealias.ProspectiveAppend(dst, needed); willReuse {
		if slicealias.AnyOverlap(outRegion, in) || slicealias.AnyOverlap(outRegion, aad) {
			return pqc.ErrInvalidInput
		}
	}
	return nil
}

func growAppendBuf(dst []byte, needed int) []byte {
	origLen := len(dst)
	if cap(dst)-origLen >= needed {
		return dst
	}
	grown := make([]byte, origLen, origLen+needed)
	copy(grown, dst)
	return grown
}

func wipeFailedAppend(dst []byte, origLen, ptLen int) {
	if cap(dst)-origLen >= ptLen {
		subtleext.ClearBytes(dst[origLen : origLen+ptLen])
	}
}

type sealOpArgs struct {
	mode      pqc.Mode
	pskRaw    []byte
	plaintext []byte
	aad       []byte
}

func (pk *PublicKey) appendSeal(dst []byte, args sealOpArgs) ([]byte, error) {
	if pk == nil || !pk.suite.valid() || pk.raw == nil {
		return nil, pqc.ErrInvalidKey
	}
	spec := pk.suite.prof.Spec
	if err := boxaead.CheckRuntimeSupport(spec.AEAD); err != nil {
		return nil, err
	}
	needed, err := singleSealSize(spec, args.plaintext)
	if err != nil {
		return nil, err
	}
	if err := checkAppendAlias(dst, needed, args.plaintext, args.aad); err != nil {
		return nil, err
	}

	sh := wire.EncodeStartHeader(wire.StartHeader{
		Version: pqc.WireVersion,
		Mode:    args.mode,
		SuiteID: spec.ID,
	})
	sr, err := cascade.SealHeader(pk.raw, cascade.HeaderParams{
		Header2: sh[:],
		UserAAD: args.aad,
		PSK:     args.pskRaw,
	})
	if err != nil {
		return nil, err
	}
	defer sr.Destroy()

	origLen := len(dst)
	dst = growAppendBuf(dst, needed)
	dst = append(dst, sh[:]...)
	dst = append(dst, sr.Enc...)
	sealed, err := boxaead.SealSingle(boxaead.Op{
		AEADID: spec.AEAD,
		Key:    &sr.DEMKey,
		Nonce:  sr.DEMNonce,
		AAD:    sr.TranscriptHash[:],
	}, dst, args.plaintext)
	if err != nil {
		subtleext.ClearBytes(dst[origLen:])
		return nil, err
	}
	return sealed, nil
}

func singleSealSize(spec pqc.SuiteSpec, plaintext []byte) (int, error) {
	overhead := wire.StartHeaderSize + spec.EncOrSaltSize + spec.TagSize
	if len(plaintext) > math.MaxInt-overhead {
		return 0, pqc.ErrMessageTooLarge
	}
	if err := boxaead.CheckAEADLimits(spec.AEAD, uint64(len(plaintext)), 32); err != nil {
		return 0, err
	}
	return overhead + len(plaintext), nil
}

// Seal encrypts plaintext anonymously to pk using ModeSingle (0x0).
func (pk *PublicKey) Seal(plaintext, aad []byte) ([]byte, error) {
	return pk.AppendSeal(nil, plaintext, aad)
}

// AppendSeal encrypts plaintext anonymously to pk using ModeSingle (0x0) and appends the packet to dst.
func (pk *PublicKey) AppendSeal(dst, plaintext, aad []byte) ([]byte, error) {
	return pk.appendSeal(dst, sealOpArgs{
		mode:      pqc.ModeSingle,
		plaintext: plaintext,
		aad:       aad,
	})
}

// SealWithPSK encrypts plaintext to pk with early and final PSK authentication using ModeSinglePSK (0x2).
func (pk *PublicKey) SealWithPSK(psk *PSK, plaintext, aad []byte) ([]byte, error) {
	return pk.AppendSealWithPSK(nil, psk, plaintext, aad)
}

// AppendSealWithPSK encrypts plaintext to pk with PSK authentication using ModeSinglePSK (0x2)
// and appends the packet to dst.
func (pk *PublicKey) AppendSealWithPSK(dst []byte, psk *PSK, plaintext, aad []byte) ([]byte, error) {
	pskRaw, err := psk.snapshot()
	if err != nil {
		return nil, err
	}
	defer subtleext.ClearBytes(pskRaw)
	return pk.appendSeal(dst, sealOpArgs{
		mode:      pqc.ModeSinglePSK,
		pskRaw:    pskRaw,
		plaintext: plaintext,
		aad:       aad,
	})
}

// PrivateKey is a recipient private key bound to a sealbox Suite with concurrent-safe Destroy.
type PrivateKey struct {
	mu sync.RWMutex
	// +checklocks:mu
	destroyed bool
	suite     Suite
	// +checklocks:mu
	raw *cascade.PrivateKey
	pub *PublicKey
}

// Suite returns the Suite bound to sk.
func (sk *PrivateKey) Suite() Suite {
	if sk == nil {
		return Suite{}
	}
	return sk.suite
}

// SuiteID returns the SuiteID bound to sk.
func (sk *PrivateKey) SuiteID() pqc.SuiteID {
	if sk == nil {
		return 0
	}
	return sk.suite.prof.Spec.ID
}

// Security returns the security metadata for sk's suite, or a zero value if sk is nil or invalid.
func (sk *PrivateKey) Security() pqc.Security {
	if sk == nil {
		return pqc.Security{}
	}
	return sk.suite.Security()
}

// PublicKey returns the immutable recipient PublicKey corresponding to sk.
func (sk *PrivateKey) PublicKey() *PublicKey {
	if sk == nil {
		return nil
	}
	return sk.pub
}

// MarshalBinary encodes sk in 34-byte v3 KeyHeader master-seed format (KeyKindSealSK = 0x3).
func (sk *PrivateKey) MarshalBinary() ([]byte, error) {
	return sk.AppendBinary(nil)
}

// AppendBinary appends the 34-byte v3 KeyHeader master-seed encoding of sk to dst.
func (sk *PrivateKey) AppendBinary(dst []byte) ([]byte, error) {
	if sk == nil || !sk.suite.valid() {
		return nil, pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed {
		return nil, pqc.ErrKeyDestroyed
	}
	if sk.raw == nil {
		return nil, pqc.ErrInvalidKey
	}
	seed, err := sk.raw.MasterSeed()
	if err != nil {
		return nil, err
	}
	defer subtleext.Clear32(&seed)
	hdr := wire.EncodeKeyHeader(wire.KeyHeader{
		Version: pqc.WireVersion,
		KeyKind: pqc.KeyKindSealSK,
		SuiteID: sk.suite.prof.Spec.ID,
	})
	dst = append(dst, hdr[:]...)
	return append(dst, seed[:]...), nil
}

// Destroy wipes private key material from sk. Repeated calls are idempotent.
func (sk *PrivateKey) Destroy() {
	if sk == nil {
		return
	}
	sk.mu.Lock()
	defer sk.mu.Unlock()
	if sk.destroyed {
		return
	}
	if sk.raw != nil {
		sk.raw.Destroy()
		sk.raw = nil
	}
	sk.destroyed = true
}

// Equal reports whether x is a sealbox.PrivateKey with identical SuiteID and secret material.
func (sk *PrivateKey) Equal(x crypto.PrivateKey) bool {
	other, ok := x.(*PrivateKey)
	if !ok || sk == nil || other == nil {
		return false
	}
	if sk == other {
		sk.mu.RLock()
		alive := !sk.destroyed && sk.raw != nil
		sk.mu.RUnlock()
		return alive
	}
	if sk.suite.prof.Spec.ID != other.suite.prof.Spec.ID {
		return false
	}
	seedA, okA := sk.snapshotSeed()
	seedB, okB := other.snapshotSeed()
	eq := okA && okB && subtleext.Equal32(&seedA, &seedB) == 1
	subtleext.Clear32(&seedA)
	subtleext.Clear32(&seedB)
	return eq
}

func (sk *PrivateKey) snapshotSeed() ([32]byte, bool) {
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed || sk.raw == nil {
		return [32]byte{}, false
	}
	seed, err := sk.raw.MasterSeed()
	return seed, err == nil
}

func (sk *PrivateKey) checkAlive() error {
	if sk == nil || !sk.suite.valid() {
		return pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed {
		return pqc.ErrKeyDestroyed
	}
	if sk.raw == nil {
		return pqc.ErrInvalidKey
	}
	return nil
}

type openOpArgs struct {
	mode       pqc.Mode
	pskRaw     []byte
	ciphertext []byte
	aad        []byte
}

func (sk *PrivateKey) appendOpen(dst []byte, args openOpArgs) ([]byte, error) {
	if err := sk.checkAlive(); err != nil {
		return nil, err
	}
	spec := sk.suite.prof.Spec
	if err := boxaead.CheckRuntimeSupport(spec.AEAD); err != nil {
		return nil, err
	}
	headerLen, ptLen, err := singleOpenSizes(spec, args.mode, args.ciphertext)
	if err != nil {
		return nil, err
	}
	if err := checkAppendAlias(dst, ptLen, args.ciphertext, args.aad); err != nil {
		return nil, err
	}
	header := args.ciphertext[:headerLen]
	enc := header[wire.StartHeaderSize:]
	body := args.ciphertext[headerLen:]

	sk.mu.RLock()
	if sk.destroyed {
		sk.mu.RUnlock()
		return nil, pqc.ErrKeyDestroyed
	}
	if sk.raw == nil {
		sk.mu.RUnlock()
		return nil, pqc.ErrInvalidKey
	}
	or, err := cascade.OpenHeader(sk.raw, enc, cascade.HeaderParams{
		Header2: header[:wire.StartHeaderSize],
		UserAAD: args.aad,
		PSK:     args.pskRaw,
	})
	sk.mu.RUnlock()
	if err != nil {
		return nil, err
	}
	defer or.Destroy()

	origLen := len(dst)
	out, err := boxaead.OpenSingle(boxaead.Op{
		AEADID: spec.AEAD,
		Key:    &or.DEMKey,
		Nonce:  or.DEMNonce,
		AAD:    or.TranscriptHash[:],
	}, dst, body)
	if err != nil {
		wipeFailedAppend(dst, origLen, ptLen)
		return nil, err
	}
	return out, nil
}

func singleOpenSizes(spec pqc.SuiteSpec, mode pqc.Mode, ciphertext []byte) (headerLen, ptLen int, err error) {
	if _, _, err := wire.DecodeStartHeaderFor(ciphertext, mode, spec.ID); err != nil {
		return 0, 0, err
	}
	headerLen = wire.StartHeaderSize + spec.EncOrSaltSize
	if len(ciphertext) < headerLen+spec.TagSize {
		return 0, 0, pqc.ErrOpenFailed
	}
	return headerLen, len(ciphertext) - headerLen - spec.TagSize, nil
}

// Open decrypts and authenticates an anonymous single-shot sealbox ciphertext (ModeSingle = 0x0).
func (sk *PrivateKey) Open(ciphertext, aad []byte) ([]byte, error) {
	return sk.AppendOpen(nil, ciphertext, aad)
}

// AppendOpen decrypts an anonymous single-shot sealbox ciphertext (ModeSingle = 0x0) and appends plaintext to dst.
func (sk *PrivateKey) AppendOpen(dst, ciphertext, aad []byte) ([]byte, error) {
	return sk.appendOpen(dst, openOpArgs{
		mode:       pqc.ModeSingle,
		ciphertext: ciphertext,
		aad:        aad,
	})
}

// OpenWithPSK decrypts and authenticates a PSK-mode single-shot sealbox ciphertext (ModeSinglePSK = 0x2).
// Wrong PSKs fail early before PQ decapsulation and return uniform ErrOpenFailed.
func (sk *PrivateKey) OpenWithPSK(psk *PSK, ciphertext, aad []byte) ([]byte, error) {
	return sk.AppendOpenWithPSK(nil, psk, ciphertext, aad)
}

// AppendOpenWithPSK decrypts a PSK-mode single-shot sealbox ciphertext (ModeSinglePSK = 0x2)
// and appends plaintext to dst.
func (sk *PrivateKey) AppendOpenWithPSK(dst []byte, psk *PSK, ciphertext, aad []byte) ([]byte, error) {
	pskRaw, err := psk.snapshot()
	if err != nil {
		return nil, err
	}
	defer subtleext.ClearBytes(pskRaw)
	return sk.appendOpen(dst, openOpArgs{
		mode:       pqc.ModeSinglePSK,
		pskRaw:     pskRaw,
		ciphertext: ciphertext,
		aad:        aad,
	})
}
