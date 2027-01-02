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
	"gosuda.org/pqc/internal/policy"
	"gosuda.org/pqc/internal/secretmem"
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
	prof     cascade.Profile
	injected bool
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
	return Suite{prof: prof, injected: hasInjectedStage(prof.Stages)}, nil
}

func hasInjectedStage(stages []pqc.KEM) bool {
	for _, stage := range stages {
		if !policy.BuiltinStage(stage) {
			return true
		}
	}
	return false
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
	if err := s.Support(pqc.OpGenerateKey).Reason; err != nil {
		return nil, err
	}
	raw, err := cascade.GeneratePrivateKey(s.prof)
	if err != nil {
		return nil, err
	}
	return s.recipientKey(raw)
}

// ParsePublicKey parses a Wire v3 public key for suite s.
func (s Suite) ParsePublicKey(encoded []byte) (*PublicKey, error) {
	if err := s.Support(pqc.OpImportPublicKey).Reason; err != nil {
		return nil, err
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

// ParsePrivateKey parses a 34-byte Wire v3 master-seed private key for suite s.
func (s Suite) ParsePrivateKey(encoded []byte) (*PrivateKey, error) {
	if err := s.Support(pqc.OpParseKey).Reason; err != nil {
		return nil, err
	}
	rawBytes, err := wire.DecodeKeyHeader(encoded, pqc.KeyKindSealSK, s.prof.Spec.ID)
	if err != nil {
		return nil, err
	}
	raw, err := cascade.ExpandPrivateKey(s.prof, rawBytes)
	if err != nil {
		return nil, err
	}
	return s.recipientKey(raw)
}

func (s Suite) recipientKey(raw *cascade.PrivateKey) (*PrivateKey, error) {
	sk := &PrivateKey{suite: s, pub: &PublicKey{suite: s, raw: raw.PublicKey()}}
	if !s.injected {
		sk.raw = raw
		return sk, nil
	}
	// Keep only the seed for injected stages. Their expanded keys must never be
	// used or destroyed while a SealBox key lock is held.
	seed, err := raw.MasterSeed()
	raw.Destroy()
	if err != nil {
		return nil, err
	}
	sk.injectedSeed = &seed
	return sk, nil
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

// ImportPSK copies a high-entropy, suite-agnostic PSK of at least 32 bytes.
func ImportPSK(raw []byte) (*PSK, error) {
	if len(raw) < MinPSKSize {
		return nil, pqc.ErrInvalidKey
	}
	cp := make([]byte, len(raw))
	copy(cp, raw)
	return &PSK{raw: cp}, nil
}

// ExportRaw returns a caller-owned copy of the raw PSK bytes.
func (p *PSK) ExportRaw() ([]byte, error) {
	return p.snapshot()
}

func (p *PSK) snapshot() ([]byte, error) {
	if p == nil {
		return nil, pqc.ErrInvalidKey
	}
	p.mu.RLock()
	defer p.mu.RUnlock()
	if err := p.checkAliveLocked(); err != nil {
		return nil, err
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
	if pk == nil || pk.raw == nil {
		return nil, pqc.ErrInvalidKey
	}
	if err := pk.suite.Support(pqc.OpSeal).Reason; err != nil {
		return nil, err
	}
	spec := pk.suite.prof.Spec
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
	// +checklocks:mu
	injectedSeed *[32]byte
	pub          *PublicKey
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

// ExportBinary returns a caller-owned 34-byte Wire v3 master-seed private key.
func (sk *PrivateKey) ExportBinary() ([]byte, error) {
	seed, err := sk.snapshotSeed()
	if err != nil {
		return nil, err
	}
	defer subtleext.Clear32(&seed)
	hdr := wire.EncodeKeyHeader(wire.KeyHeader{
		Version: pqc.WireVersion,
		KeyKind: pqc.KeyKindSealSK,
		SuiteID: sk.suite.prof.Spec.ID,
	})
	out := make([]byte, wire.KeyHeaderSize+len(seed))
	copy(out, hdr[:])
	copy(out[wire.KeyHeaderSize:], seed[:])
	return out, nil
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
	if sk.injectedSeed != nil {
		subtleext.Clear32(sk.injectedSeed)
		sk.injectedSeed = nil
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
		return sk.checkAlive() == nil
	}
	if sk.suite.prof.Spec.ID != other.suite.prof.Spec.ID {
		return false
	}
	seedA, errA := sk.snapshotSeed()
	seedB, errB := other.snapshotSeed()
	eq := errA == nil && errB == nil && subtleext.Equal32(&seedA, &seedB) == 1
	subtleext.Clear32(&seedA)
	subtleext.Clear32(&seedB)
	return eq
}

func (sk *PrivateKey) snapshotSeed() ([32]byte, error) {
	if sk == nil || sk.pub == nil {
		return [32]byte{}, pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed {
		return [32]byte{}, pqc.ErrKeyDestroyed
	}
	if sk.injectedSeed != nil {
		return *sk.injectedSeed, nil
	}
	return sk.raw.MasterSeed()
}

func (sk *PrivateKey) checkAlive() error {
	if sk == nil || sk.pub == nil {
		return pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed {
		return pqc.ErrKeyDestroyed
	}
	return nil
}

// openEnvelope checks the key's lifetime before accessing key material,
// since a stream header read can call user code. Native suites execute
// decapsulation under secretmem.Do; user-injected pqc.KEM stages execute
// outside secretmem.Do because runtime/secret.Do forbids spawning goroutines.
func (sk *PrivateKey) openEnvelope(enc []byte, params cascade.HeaderParams) (cascade.OpenResult, error) {
	if sk == nil {
		return cascade.OpenResult{}, pqc.ErrInvalidKey
	}
	res, seed, injected, err := sk.openEnvelopeNativeOrSeed(enc, params)
	if err != nil || !injected {
		return res, err
	}
	defer subtleext.Clear32(&seed)
	raw, err := cascade.ExpandPrivateKey(sk.suite.prof, seed[:])
	subtleext.Clear32(&seed)
	if err != nil {
		return cascade.OpenResult{}, err
	}
	defer raw.Destroy()
	return cascade.OpenHeader(raw, enc, params)
}

func (sk *PrivateKey) openEnvelopeNativeOrSeed(enc []byte, params cascade.HeaderParams) (cascade.OpenResult, [32]byte, bool, error) {
	if sk == nil {
		return cascade.OpenResult{}, [32]byte{}, false, pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed {
		return cascade.OpenResult{}, [32]byte{}, false, pqc.ErrKeyDestroyed
	}
	if seedPtr := sk.injectedSeed; seedPtr != nil {
		return cascade.OpenResult{}, *seedPtr, true, nil
	}
	raw := sk.raw
	var res cascade.OpenResult
	var err error
	secretmem.Do(func() {
		res, err = cascade.OpenHeader(raw, enc, params)
	})
	return res, [32]byte{}, false, err
}

type openOpArgs struct {
	mode       pqc.Mode
	pskRaw     []byte
	ciphertext []byte
	aad        []byte
}

func (sk *PrivateKey) appendOpen(dst []byte, args openOpArgs) ([]byte, error) {
	if err := sk.Support(pqc.OpOpen).Reason; err != nil {
		return nil, err
	}
	spec := sk.suite.prof.Spec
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
	params := cascade.HeaderParams{
		Header2: header[:wire.StartHeaderSize],
		UserAAD: args.aad,
		PSK:     args.pskRaw,
	}

	or, envErr := sk.openEnvelope(enc, params)
	if envErr != nil {
		return nil, envErr
	}
	defer or.Destroy()

	origLen := len(dst)
	var out []byte
	var aeadErr error
	secretmem.Do(func() {
		out, aeadErr = boxaead.OpenSingle(boxaead.Op{
			AEADID: spec.AEAD,
			Key:    &or.DEMKey,
			Nonce:  or.DEMNonce,
			AAD:    or.TranscriptHash[:],
		}, dst, body)
	})
	if aeadErr != nil {
		wipeFailedAppend(dst, origLen, ptLen)
		return nil, aeadErr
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
