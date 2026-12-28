// Package psk implements deniable pre-shared-key authenticated post-quantum boxes
// using RFC 9370-inspired serial cascaded KEM envelopes with early (ck_0) and late
// (ck_final) PSK mixing + CMT-4 AEAD DEM (Kind = 0x07).
package psk

import (
	"crypto"
	"crypto/rand"
	"crypto/subtle"
	"errors"
	"sync"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/boxaead"
	"gosuda.org/pqc/internal/cascade"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/internal/wire"
)

// PSKSize is the required 32-byte pre-shared key size.
const PSKSize = 32

// Suite represents a validated serial cascaded authbox/psk suite.
type Suite struct {
	prof cascade.Profile
}

func mlkem1024Stage() pqc.StageKEM {
	return cascade.MLKEM1024Stage()
}

func builtInSuite(id pqc.SuiteID) Suite {
	spec, _ := pqc.LookupSuiteSpec(id)
	return Suite{
		prof: cascade.Profile{
			Spec:      spec,
			Classical: spec.ClassicalKEM,
			AEAD:      spec.AEAD,
			Stages:    []pqc.StageKEM{mlkem1024Stage()},
		},
	}
}

// SuiteX448MLKEM1024AEGIS256 returns the default authbox/psk suite 0x0291.
func SuiteX448MLKEM1024AEGIS256() Suite {
	return builtInSuite(pqc.SuiteAuthBoxPSKX448MLKEM1024AEGIS256)
}

// SuiteP384MLKEM1024AES256GCM returns the NIST/FIPS authbox/psk suite 0x0292.
func SuiteP384MLKEM1024AES256GCM() Suite {
	return builtInSuite(pqc.SuiteAuthBoxPSKP384MLKEM1024AES256GCM)
}

// SuiteByID looks up a built-in Tier 1 authbox/psk suite by SuiteID.
func SuiteByID(id pqc.SuiteID) (Suite, error) {
	meta, ok := lookupBuiltInPSKSuiteCore(uint16(id))
	if !ok {
		return Suite{}, pqc.ErrUnsupportedSuite
	}
	if meta.SuiteID == pskCoreSuiteX448AEGIS {
		return SuiteX448MLKEM1024AEGIS256(), nil
	}
	return SuiteP384MLKEM1024AES256GCM(), nil
}

// NewCascadedSuite constructs a validated serial cascaded authbox/psk Suite.
func NewCascadedSuite(spec pqc.SuiteSpec, classical pqc.ClassicalKEMID, aead pqc.AEADID, stages ...pqc.StageKEM) (Suite, error) {
	regSpec, ok := pqc.LookupSuiteSpec(spec.ID)
	if !ok || regSpec.SingleKind != pqc.KindAuthBoxPSK {
		return Suite{}, pqc.ErrUnsupportedSuite
	}
	if regSpec != spec {
		return Suite{}, pqc.ErrSuiteMismatch
	}
	prof := cascade.Profile{
		Spec:      regSpec,
		Classical: classical,
		AEAD:      aead,
		Stages:    append([]pqc.StageKEM(nil), stages...),
	}
	if err := cascade.ValidateProfile(prof); err != nil {
		return Suite{}, err
	}
	return Suite{prof: prof}, nil
}

func (s Suite) coreMeta() pskSuiteMeta {
	return pskSuiteMeta{
		SuiteID:       uint16(s.prof.Spec.ID),
		SingleKind:    uint8(s.prof.Spec.SingleKind),
		StageCount:    len(s.prof.Stages),
		EncOrSaltSize: s.prof.Spec.EncOrSaltSize,
		TagSize:       s.prof.Spec.TagSize,
	}
}

func (s Suite) valid() bool {
	return validPSKSuiteMetaCore(s.coreMeta())
}

// ID returns the 16-bit SuiteID of s.
func (s Suite) ID() pqc.SuiteID { return s.prof.Spec.ID }

// Name returns the canonical suite name, or "psk-invalid" for zero/invalid suites.
func (s Suite) Name() string {
	if !s.valid() {
		return "psk-invalid"
	}
	return s.prof.Spec.Name
}

// Spec returns the immutable SuiteSpec metadata for s.
func (s Suite) Spec() pqc.SuiteSpec { return s.prof.Spec }

// SealOverhead returns the exact byte overhead added by Seal, or 0 for invalid suites.
func (s Suite) SealOverhead() int {
	_, overhead, ok := computePSKSealOverheadCore(s.coreMeta())
	if !ok {
		return 0
	}
	return overhead
}

// PSK holds a dedicated 32-byte pre-shared key (KeyKindAuthPSK = 0x08).
type PSK struct {
	mu sync.RWMutex
	// +checklocks:mu
	destroyed bool
	suite     Suite
	// +checklocks:mu
	raw [PSKSize]byte
}

// GeneratePSK generates a fresh random 32-byte PSK bound to suite s.
func GeneratePSK(s Suite) (*PSK, error) {
	if !s.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	k := &PSK{suite: s}
	_, _ = rand.Read(k.raw[:])
	return k, nil
}

// NewPSK wraps a 32-byte pre-shared key bound to suite s.
func NewPSK(s Suite, raw []byte) (*PSK, error) {
	if !s.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	if !validPSKRawLenCore(len(raw)) {
		return nil, pqc.ErrInvalidKey
	}
	k := &PSK{suite: s}
	if !copyPSKBytesCore(&k.raw, raw) {
		return nil, pqc.ErrInvalidKey
	}
	return k, nil
}

// UnmarshalPSK parses a GPQK-tagged PSK (KeyKindAuthPSK = 0x08) for suite s.
func (s Suite) UnmarshalPSK(encoded []byte) (*PSK, error) {
	if !s.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	raw, err := wire.DecodeKeyHeader(encoded, pqc.KeyKindAuthPSK, s.prof.Spec.ID)
	if err != nil {
		return nil, err
	}
	return NewPSK(s, raw)
}

// Suite returns the Suite bound to k.
func (k *PSK) Suite() Suite {
	if k == nil {
		return Suite{}
	}
	return k.suite
}

// SuiteID returns the SuiteID bound to k.
func (k *PSK) SuiteID() pqc.SuiteID {
	if k == nil {
		return 0
	}
	return k.suite.prof.Spec.ID
}

// Bytes returns a fresh 32-byte copy of k.
func (k *PSK) Bytes() ([]byte, error) {
	var raw [PSKSize]byte
	if err := k.snapshot(&raw); err != nil {
		return nil, err
	}
	out := make([]byte, PSKSize)
	copy(out, raw[:])
	subtleext.Clear32(&raw)
	return out, nil
}

// BytesTo copies the 32-byte raw PSK into dst without heap allocation.
func (k *PSK) BytesTo(dst []byte) error {
	if !validPSKRawLenCore(len(dst)) {
		return pqc.ErrShortBuffer
	}
	var raw [PSKSize]byte
	if err := k.snapshot(&raw); err != nil {
		return err
	}
	ok := copyPSKToSliceCore(dst, &raw)
	subtleext.Clear32(&raw)
	if !ok {
		return pqc.ErrShortBuffer
	}
	return nil
}

// MarshalBinary encodes k in GPQK tagged binary format (KeyKindAuthPSK = 0x08).
func (k *PSK) MarshalBinary() ([]byte, error) {
	return k.AppendBinary(nil)
}

// AppendBinary appends the GPQK tagged binary encoding of k to dst.
func (k *PSK) AppendBinary(dst []byte) ([]byte, error) {
	var raw [PSKSize]byte
	defer subtleext.Clear32(&raw)
	if err := k.snapshot(&raw); err != nil {
		return nil, err
	}
	return appendGPQK(dst, pqc.KeyKindAuthPSK, k.suite.prof.Spec.ID, raw[:])
}

// Destroy wipes PSK material from k.
func (k *PSK) Destroy() {
	if k == nil {
		return
	}
	k.mu.Lock()
	defer k.mu.Unlock()
	if k.destroyed {
		return
	}
	subtleext.Clear32(&k.raw)
	k.destroyed = true
}

func (k *PSK) snapshot(dst *[PSKSize]byte) error {
	if k == nil || !k.suite.valid() {
		return pqc.ErrInvalidKey
	}
	k.mu.RLock()
	defer k.mu.RUnlock()
	if k.destroyed {
		return pqc.ErrKeyDestroyed
	}
	*dst = k.raw
	return nil
}

// Equal reports whether x is a PSK with identical SuiteID and secret bytes.
func (k *PSK) Equal(x crypto.PrivateKey) bool {
	other, ok := x.(*PSK)
	if !ok || k == nil || other == nil {
		return false
	}
	if k == other {
		if !k.suite.valid() {
			return false
		}
		k.mu.RLock()
		alive := !k.destroyed
		k.mu.RUnlock()
		return alive
	}
	if k.suite.prof.Spec.ID != other.suite.prof.Spec.ID {
		return false
	}
	var a, b [PSKSize]byte
	defer subtleext.Clear32(&a)
	defer subtleext.Clear32(&b)
	if err := k.snapshot(&a); err != nil {
		return false
	}
	if err := other.snapshot(&b); err != nil {
		return false
	}
	return subtle.ConstantTimeCompare(a[:], b[:]) == 1
}

// RecipientPublicKey is a dedicated PSK-mode recipient KEM public key (KeyKindAuthPSKRecipPK = 0x09).
type RecipientPublicKey struct {
	suite Suite
	raw   *cascade.PublicKey
}

// Suite returns the Suite bound to pk.
func (pk *RecipientPublicKey) Suite() Suite {
	if pk == nil {
		return Suite{}
	}
	return pk.suite
}

// SuiteID returns the SuiteID bound to pk.
func (pk *RecipientPublicKey) SuiteID() pqc.SuiteID {
	if pk == nil {
		return 0
	}
	return pk.suite.prof.Spec.ID
}

// MarshalBinary encodes pk in GPQK tagged binary format (KeyKindAuthPSKRecipPK = 0x09).
func (pk *RecipientPublicKey) MarshalBinary() ([]byte, error) {
	return pk.AppendBinary(nil)
}

// AppendBinary appends the GPQK tagged binary encoding of pk to dst.
func (pk *RecipientPublicKey) AppendBinary(dst []byte) ([]byte, error) {
	if pk == nil || !pk.suite.valid() || pk.raw == nil {
		return nil, pqc.ErrInvalidKey
	}
	return appendGPQK(dst, pqc.KeyKindAuthPSKRecipPK, pk.suite.prof.Spec.ID, pk.raw.Raw)
}

// Equal reports whether x is a RecipientPublicKey with identical SuiteID and bytes.
func (pk *RecipientPublicKey) Equal(x crypto.PublicKey) bool {
	other, ok := x.(*RecipientPublicKey)
	if !ok || pk == nil || other == nil || pk.raw == nil || other.raw == nil {
		return false
	}
	return pk.suite.prof.Spec.ID == other.suite.prof.Spec.ID && pk.raw.Equal(other.raw)
}

// UnmarshalRecipientPublicKey parses a GPQK-tagged RecipientPublicKey (0x09) for suite s.
func (s Suite) UnmarshalRecipientPublicKey(encoded []byte) (*RecipientPublicKey, error) {
	if !s.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	rawBytes, err := wire.DecodeKeyHeader(encoded, pqc.KeyKindAuthPSKRecipPK, s.prof.Spec.ID)
	if err != nil {
		return nil, err
	}
	raw, err := cascade.ParsePublicKey(s.prof, rawBytes)
	if err != nil {
		return nil, err
	}
	return &RecipientPublicKey{suite: s, raw: raw}, nil
}

// RecipientPrivateKey is a dedicated PSK-mode recipient KEM private key (KeyKindAuthPSKRecipSK = 0x0A).
type RecipientPrivateKey struct {
	mu sync.RWMutex
	// +checklocks:mu
	destroyed bool
	suite     Suite
	// +checklocks:mu
	raw *cascade.PrivateKey
	pub *RecipientPublicKey
}

// GenerateRecipientKey generates a fresh recipient KEM keypair for suite s.
func GenerateRecipientKey(s Suite) (*RecipientPrivateKey, error) {
	if !s.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	raw, err := cascade.GeneratePrivateKey(s.prof)
	if err != nil {
		return nil, err
	}
	return &RecipientPrivateKey{
		suite: s,
		raw:   raw,
		pub:   &RecipientPublicKey{suite: s, raw: raw.PublicKey()},
	}, nil
}

// UnmarshalRecipientPrivateKey parses a 40-byte GPQK-tagged RecipientPrivateKey (0x0A) for suite s.
func (s Suite) UnmarshalRecipientPrivateKey(encoded []byte) (*RecipientPrivateKey, error) {
	if !s.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	rawBytes, err := wire.DecodeKeyHeader(encoded, pqc.KeyKindAuthPSKRecipSK, s.prof.Spec.ID)
	if err != nil {
		return nil, err
	}
	raw, err := cascade.ExpandPrivateKey(s.prof, rawBytes)
	if err != nil {
		return nil, err
	}
	return &RecipientPrivateKey{
		suite: s,
		raw:   raw,
		pub:   &RecipientPublicKey{suite: s, raw: raw.PublicKey()},
	}, nil
}

// Suite returns the Suite bound to sk.
func (sk *RecipientPrivateKey) Suite() Suite {
	if sk == nil {
		return Suite{}
	}
	return sk.suite
}

// SuiteID returns the SuiteID bound to sk.
func (sk *RecipientPrivateKey) SuiteID() pqc.SuiteID {
	if sk == nil {
		return 0
	}
	return sk.suite.prof.Spec.ID
}

// PublicKey returns the immutable RecipientPublicKey corresponding to sk.
func (sk *RecipientPrivateKey) PublicKey() *RecipientPublicKey {
	if sk == nil {
		return nil
	}
	return sk.pub
}

// MarshalBinary encodes sk in 40-byte GPQK master-seed format (KeyKindAuthPSKRecipSK = 0x0A).
func (sk *RecipientPrivateKey) MarshalBinary() ([]byte, error) {
	return sk.AppendBinary(nil)
}

// AppendBinary appends the 40-byte GPQK master-seed encoding of sk to dst.
func (sk *RecipientPrivateKey) AppendBinary(dst []byte) ([]byte, error) {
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
	return appendGPQK(dst, pqc.KeyKindAuthPSKRecipSK, sk.suite.prof.Spec.ID, seed[:])
}

// Destroy wipes private key material from sk.
func (sk *RecipientPrivateKey) Destroy() {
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

// Equal reports whether x is a RecipientPrivateKey with identical SuiteID and secret material.
func (sk *RecipientPrivateKey) Equal(x crypto.PrivateKey) bool {
	other, ok := x.(*RecipientPrivateKey)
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

func (sk *RecipientPrivateKey) snapshotSeed() ([32]byte, bool) {
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed || sk.raw == nil {
		return [32]byte{}, false
	}
	seed, err := sk.raw.MasterSeed()
	return seed, err == nil
}

func (sk *RecipientPrivateKey) checkAlive() error {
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

// Seal encrypts and authenticates plaintext using early + late PSK mixing over the serial cascaded KEM envelope.
//
//nolint:complexity // exported API signature requires 5 parameters
func Seal(key *PSK, recipPK *RecipientPublicKey, pskID, plaintext, aad []byte) ([]byte, error) {
	var pskRaw [PSKSize]byte
	defer subtleext.Clear32(&pskRaw)
	if err := validatePSKSealArgs(recipPK, key, pskID, &pskRaw); err != nil {
		return nil, err
	}
	spec := recipPK.suite.prof.Spec
	fh := wire.EncodeFixedHeader(wire.FixedHeader{
		Version: pqc.WireVersion,
		Kind:    pqc.KindAuthBoxPSK,
		SuiteID: spec.ID,
		Flags:   spec.RequiredFlags,
	})
	sr, err := cascade.SealHeader(recipPK.raw, cascade.HeaderParams{
		Header9: fh[:],
		UserAAD: aad,
		PSK:     pskRaw[:],
		PSKID:   pskID,
	})
	if err != nil {
		return nil, err
	}
	defer sr.Destroy()

	if !validatePSKDerivedMaterialCore(len(sr.Enc), spec.EncOrSaltSize, len(sr.DEMNonce), len(sr.TranscriptHash)) {
		return nil, pqc.ErrInvalidInput
	}
	hdrLen, totalCap, ok := computePSKSealOutLayoutCore(len(sr.Enc), len(plaintext), spec.TagSize)
	if !ok {
		return nil, pqc.ErrMessageTooLarge
	}
	out := make([]byte, hdrLen, totalCap)
	copy(out[:wire.FixedHeaderSize], fh[:])
	copy(out[wire.FixedHeaderSize:], sr.Enc)
	return boxaead.SealSingle(boxaead.Op{
		AEADID: spec.AEAD,
		Key:    &sr.DEMKey,
		Nonce:  sr.DEMNonce,
		AAD:    sr.TranscriptHash[:],
	}, out, plaintext)
}

func mapPSKCoreErr(code uint8) error {
	switch code {
	case pskCoreErrKeyDestroyed:
		return pqc.ErrKeyDestroyed
	case pskCoreErrSuiteMismatch:
		return pqc.ErrSuiteMismatch
	case pskCoreErrInvalidInput:
		return pqc.ErrInvalidInput
	case pskCoreErrOpenFailed:
		return pqc.ErrOpenFailed
	default:
		return pqc.ErrInvalidKey
	}
}

func snapshotPSKState(preSharedKey *PSK, dst *[PSKSize]byte) (suiteID uint16, valid, destroyed bool) {
	if preSharedKey == nil || !preSharedKey.suite.valid() {
		return 0, false, false
	}
	suiteID = uint16(preSharedKey.suite.prof.Spec.ID)
	if err := preSharedKey.snapshot(dst); err != nil {
		return suiteID, errors.Is(err, pqc.ErrKeyDestroyed), errors.Is(err, pqc.ErrKeyDestroyed)
	}
	return suiteID, true, false
}

func validatePSKSealArgs(recipPK *RecipientPublicKey, preSharedKey *PSK, pskID []byte, dst *[PSKSize]byte) error {
	recipValid := recipPK != nil && recipPK.suite.valid() && recipPK.raw != nil
	var recipID uint16
	if recipValid {
		recipID = uint16(recipPK.suite.prof.Spec.ID)
	}
	var pskSuiteID uint16
	var pskValid, pskDestroyed bool
	if recipValid {
		pskSuiteID, pskValid, pskDestroyed = snapshotPSKState(preSharedKey, dst)
	}
	errCode, ok := validatePSKSealPrecondsCore(pskSealCheck{
		RecipSuiteID: recipID,
		RecipValid:   recipValid,
		PSKSuiteID:   pskSuiteID,
		PSKValid:     pskValid,
		PSKDestroyed: pskDestroyed,
		PSKIDLen:     len(pskID),
	})
	if !ok {
		subtleext.Clear32(dst)
		return mapPSKCoreErr(errCode)
	}
	return nil
}

// Open decrypts and authenticates an authbox/psk ciphertext, gating Stage 0 via early ck_0 PSK mixing.
//
//nolint:complexity // exported API signature requires 5 parameters
func Open(key *PSK, recipSK *RecipientPrivateKey, pskID, ciphertext, aad []byte) ([]byte, error) {
	var pskRaw [PSKSize]byte
	defer subtleext.Clear32(&pskRaw)
	if err := key.snapshot(&pskRaw); err != nil {
		return nil, err
	}
	headerLen, err := validatePSKOpenArgs(recipSK, key, pskID, ciphertext)
	if err != nil {
		return nil, err
	}
	spec := recipSK.suite.prof.Spec
	header := ciphertext[:headerLen]
	body := ciphertext[headerLen:]

	recipSK.mu.RLock()
	if recipSK.destroyed {
		recipSK.mu.RUnlock()
		return nil, pqc.ErrKeyDestroyed
	}
	if recipSK.raw == nil {
		recipSK.mu.RUnlock()
		return nil, pqc.ErrInvalidKey
	}
	or, err := cascade.OpenHeader(recipSK.raw, header[wire.FixedHeaderSize:], cascade.HeaderParams{
		Header9: header[:wire.FixedHeaderSize],
		UserAAD: aad,
		PSK:     pskRaw[:],
		PSKID:   pskID,
	})
	recipSK.mu.RUnlock()
	if err != nil {
		return nil, err
	}
	defer or.Destroy()

	if !validatePSKDerivedMaterialCore(len(header)-wire.FixedHeaderSize, spec.EncOrSaltSize, len(or.DEMNonce), len(or.TranscriptHash)) {
		return nil, pqc.ErrOpenFailed
	}
	return boxaead.OpenSingle(boxaead.Op{
		AEADID: spec.AEAD,
		Key:    &or.DEMKey,
		Nonce:  or.DEMNonce,
		AAD:    or.TranscriptHash[:],
	}, nil, body)
}

func validatePSKOpenArgs(recipSK *RecipientPrivateKey, preSharedKey *PSK, pskID, ciphertext []byte) (int, error) {
	errAlive := recipSK.checkAlive()
	recipDestroyed := errors.Is(errAlive, pqc.ErrKeyDestroyed)
	recipValid := errAlive == nil || recipDestroyed
	pskValid := preSharedKey != nil && preSharedKey.suite.valid()
	var recipID, pskSuiteID uint16
	if recipValid {
		recipID = uint16(recipSK.suite.prof.Spec.ID)
	}
	if pskValid {
		pskSuiteID = uint16(preSharedKey.suite.prof.Spec.ID)
	}
	errCode, ok := validatePSKOpenPrecondsCore(pskOpenCheck{
		RecipSuiteID:   recipID,
		RecipValid:     recipValid,
		RecipDestroyed: recipDestroyed,
		PSKSuiteID:     pskSuiteID,
		PSKValid:       pskValid,
		PSKIDLen:       len(pskID),
	})
	if !ok {
		return 0, mapPSKCoreErr(errCode)
	}
	spec := recipSK.suite.prof.Spec
	if _, _, err := wire.ValidateSingleHeader(ciphertext, spec.ID); err != nil {
		return 0, err
	}
	headerLen, _, boundsOK := validatePSKOpenBoundsCore(recipSK.suite.coreMeta(), len(ciphertext))
	if !boundsOK {
		return 0, pqc.ErrOpenFailed
	}
	return headerLen, nil
}

func appendGPQK(dst []byte, kind pqc.KeyKind, suiteID pqc.SuiteID, raw []byte) ([]byte, error) {
	if _, ok := validateGPQKPayloadLenCore(uint8(kind), len(raw)); !ok {
		return nil, pqc.ErrInvalidKey
	}
	hdr := wire.EncodeKeyHeader(wire.KeyHeader{
		Version: pqc.WireVersion,
		KeyKind: kind,
		SuiteID: suiteID,
	})
	dst = append(dst, hdr[:]...)
	return append(dst, raw...), nil
}
