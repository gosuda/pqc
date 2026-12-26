// Package psk implements deniable pre-shared-key authenticated post-quantum boxes
// using HPKE mode_psk + ExportOnly + CMT-4 AEAD (Kind = 0x07).
package psk

import (
	"crypto"
	"crypto/rand"
	"crypto/subtle"
	"sync"

	"gosuda.org/pqc"
	"gosuda.org/pqc/hpke"
	"gosuda.org/pqc/internal/boxaead"
	"gosuda.org/pqc/internal/keccak"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/internal/wire"
)

const (
	// PSKSize is the required 32-byte pre-shared key size.
	PSKSize = 32

	domAuthBoxPSKInfo   = "gosuda.pqc.authbox.psk.v1"
	domAuthBoxPSKExpKey = "gosuda.pqc.authbox.psk.key.v1"
)

// Suite represents a validated authbox/psk suite.
type Suite struct {
	spec pqc.SuiteSpec
	kem  hpke.KEM
	kdf  hpke.KDF
}

// SuiteXWingAEGIS256 returns suite 0x0281 (X-Wing + SHAKE256 + AEGIS-256-CMT, HPKE mode_psk).
func SuiteXWingAEGIS256() Suite {
	s, err := NewValidatedSuite(pqc.SuiteAuthBoxPSKXWingAEGIS256, hpke.XWing())
	if err != nil {
		panic("authbox/psk: invalid built-in suite")
	}
	return s
}

// SuiteByID looks up a built-in Tier 1 authbox/psk suite by SuiteID.
func SuiteByID(id pqc.SuiteID) (Suite, error) {
	if id == pqc.SuiteAuthBoxPSKXWingAEGIS256 {
		return SuiteXWingAEGIS256(), nil
	}
	return Suite{}, pqc.ErrUnsupportedSuite
}

// NewValidatedSuite constructs an authbox/psk Suite after verifying kem against specID.
func NewValidatedSuite(specID pqc.SuiteID, kem hpke.KEM) (Suite, error) {
	spec, ok := pqc.LookupSuiteSpec(specID)
	if !ok || spec.SingleKind != pqc.KindAuthBoxPSK {
		return Suite{}, pqc.ErrUnsupportedSuite
	}
	if !kemMatchesSpec(spec, kem) {
		return Suite{}, pqc.ErrSuiteMismatch
	}
	kdf, err := hpke.NewKDF(spec.KDFAlgID)
	if err != nil {
		return Suite{}, err
	}
	if _, err := boxaead.TagSize(spec.AEAD); err != nil {
		return Suite{}, err
	}
	return Suite{spec: spec, kem: kem, kdf: kdf}, nil
}

func kemMatchesSpec(spec pqc.SuiteSpec, kem hpke.KEM) bool {
	return kem.ID() == spec.KEMAlgID && kem.PublicKeySize() == spec.KEMPKSize &&
		kem.PrivateKeySize() == spec.KEMSKSize && kem.EncSize() == spec.EncOrSaltSize &&
		kem.SharedSecretSize() == 32
}

func (s Suite) valid() bool { return s.spec.ID != 0 && s.kem.ID() != 0 }

// ID returns the 16-bit SuiteID of s.
func (s Suite) ID() pqc.SuiteID { return s.spec.ID }

// Name returns the canonical suite name.
func (s Suite) Name() string { return s.spec.Name }

// Spec returns the immutable SuiteSpec metadata for s.
func (s Suite) Spec() pqc.SuiteSpec { return s.spec }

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
	if len(raw) != PSKSize {
		return nil, pqc.ErrInvalidKey
	}
	k := &PSK{suite: s}
	copy(k.raw[:], raw)
	return k, nil
}

// UnmarshalPSK parses a GPQK-tagged PSK (KeyKindAuthPSK = 0x08) for suite s.
func (s Suite) UnmarshalPSK(encoded []byte) (*PSK, error) {
	if !s.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	raw, err := wire.DecodeKeyHeader(encoded, pqc.KeyKindAuthPSK, s.spec.ID)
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
	return k.suite.spec.ID
}

// MarshalBinary encodes k in GPQK tagged binary format (KeyKindAuthPSK = 0x08).
func (k *PSK) MarshalBinary() ([]byte, error) {
	if k == nil || !k.suite.valid() {
		return nil, pqc.ErrInvalidKey
	}
	k.mu.RLock()
	defer k.mu.RUnlock()
	if k.destroyed {
		return nil, pqc.ErrKeyDestroyed
	}
	return encodeGPQK(pqc.KeyKindAuthPSK, k.suite.spec.ID, k.raw[:]), nil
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
	if k.suite.spec.ID != other.suite.spec.ID {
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
	raw   *hpke.PublicKey
	hash  [64]byte
}

func newRecipientPublicKey(s Suite, raw *hpke.PublicKey) *RecipientPublicKey {
	return &RecipientPublicKey{
		suite: s,
		raw:   raw,
		hash:  keccak.SumSHA3512(raw.Bytes()),
	}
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
	return pk.suite.spec.ID
}

// MarshalBinary encodes pk in GPQK tagged binary format (KeyKindAuthPSKRecipPK = 0x09).
func (pk *RecipientPublicKey) MarshalBinary() ([]byte, error) {
	if pk == nil || !pk.suite.valid() || pk.raw == nil {
		return nil, pqc.ErrInvalidKey
	}
	return encodeGPQK(pqc.KeyKindAuthPSKRecipPK, pk.suite.spec.ID, pk.raw.Bytes()), nil
}

// Equal reports whether x is a RecipientPublicKey with identical SuiteID and bytes.
func (pk *RecipientPublicKey) Equal(x crypto.PublicKey) bool {
	other, ok := x.(*RecipientPublicKey)
	if !ok || pk == nil || other == nil || pk.raw == nil || other.raw == nil {
		return false
	}
	return pk.suite.spec.ID == other.suite.spec.ID && pk.raw.Equal(other.raw)
}

// UnmarshalRecipientPublicKey parses a GPQK-tagged RecipientPublicKey (0x09) for suite s.
func (s Suite) UnmarshalRecipientPublicKey(encoded []byte) (*RecipientPublicKey, error) {
	if !s.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	rawBytes, err := wire.DecodeKeyHeader(encoded, pqc.KeyKindAuthPSKRecipPK, s.spec.ID)
	if err != nil {
		return nil, err
	}
	if len(rawBytes) != s.spec.KEMPKSize {
		return nil, pqc.ErrInvalidKey
	}
	raw, err := s.kem.NewPublicKey(rawBytes)
	if err != nil {
		return nil, err
	}
	return newRecipientPublicKey(s, raw), nil
}

// RecipientPrivateKey is a dedicated PSK-mode recipient KEM private key (KeyKindAuthPSKRecipSK = 0x0A).
type RecipientPrivateKey struct {
	mu sync.RWMutex
	// +checklocks:mu
	destroyed bool
	suite     Suite
	// +checklocks:mu
	raw *hpke.PrivateKey
	pub *RecipientPublicKey
}

// GenerateRecipientKey generates a fresh recipient KEM keypair for suite s.
func GenerateRecipientKey(s Suite) (*RecipientPrivateKey, error) {
	if !s.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	raw, err := s.kem.GenerateKey()
	if err != nil {
		return nil, err
	}
	return &RecipientPrivateKey{
		suite: s,
		raw:   raw,
		pub:   newRecipientPublicKey(s, raw.PublicKey()),
	}, nil
}

// UnmarshalRecipientPrivateKey parses a GPQK-tagged RecipientPrivateKey (0x0A) for suite s.
func (s Suite) UnmarshalRecipientPrivateKey(encoded []byte) (*RecipientPrivateKey, error) {
	if !s.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	rawBytes, err := wire.DecodeKeyHeader(encoded, pqc.KeyKindAuthPSKRecipSK, s.spec.ID)
	if err != nil {
		return nil, err
	}
	if len(rawBytes) != s.spec.KEMSKSize {
		return nil, pqc.ErrInvalidKey
	}
	raw, err := s.kem.NewPrivateKey(rawBytes)
	if err != nil {
		return nil, err
	}
	return &RecipientPrivateKey{
		suite: s,
		raw:   raw,
		pub:   newRecipientPublicKey(s, raw.PublicKey()),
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
	return sk.suite.spec.ID
}

// PublicKey returns the immutable RecipientPublicKey corresponding to sk.
func (sk *RecipientPrivateKey) PublicKey() *RecipientPublicKey {
	if sk == nil {
		return nil
	}
	return sk.pub
}

// MarshalBinary encodes sk in GPQK tagged binary format (KeyKindAuthPSKRecipSK = 0x0A).
func (sk *RecipientPrivateKey) MarshalBinary() ([]byte, error) {
	if sk == nil {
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
	rawBytes, err := sk.raw.Bytes()
	if err != nil {
		return nil, err
	}
	defer subtleext.ClearBytes(rawBytes)
	return encodeGPQK(pqc.KeyKindAuthPSKRecipSK, sk.suite.spec.ID, rawBytes), nil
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
	if sk.suite.spec.ID != other.suite.spec.ID {
		return false
	}
	a, err := sk.MarshalBinary()
	if err != nil {
		return false
	}
	defer subtleext.ClearBytes(a)
	b, err := other.MarshalBinary()
	if err != nil {
		return false
	}
	defer subtleext.ClearBytes(b)
	return subtle.ConstantTimeCompare(a, b) == 1
}

func buildPSKInfo(fh [wire.FixedHeaderSize]byte, pkHash [64]byte, pskID []byte) []byte {
	idHash := keccak.SumSHA3512(pskID)
	info := make([]byte, 0, len(domAuthBoxPSKInfo)+wire.FixedHeaderSize+len(pkHash)+len(idHash))
	info = append(info, domAuthBoxPSKInfo...)
	info = append(info, fh[:]...)
	info = append(info, pkHash[:]...)
	return append(info, idHash[:]...)
}

// Seal encrypts and authenticates plaintext using HPKE mode_psk + ExportOnly + CMT-4 AEAD.
func (k *PSK) Seal(recipPK *RecipientPublicKey, pskID, plaintext, aad []byte) ([]byte, error) {
	var pskRaw [PSKSize]byte
	defer subtleext.Clear32(&pskRaw)
	if err := validatePSKSealArgs(recipPK, k, pskID, &pskRaw); err != nil {
		return nil, err
	}
	spec := recipPK.suite.spec
	fh := wire.EncodeFixedHeader(wire.FixedHeader{
		Version: pqc.WireVersion,
		Kind:    pqc.KindAuthBoxPSK,
		SuiteID: spec.ID,
		Flags:   spec.RequiredFlags,
	})
	info := buildPSKInfo(fh, recipPK.hash, pskID)
	s := hpke.Suite{KDF: recipPK.suite.kdf, AEAD: hpke.ExportOnly()}
	enc, sender, err := s.NewSenderPSK(recipPK.raw, hpke.PSK{Key: pskRaw[:], ID: pskID}, info)
	if err != nil {
		return nil, err
	}
	defer sender.Destroy()

	exportKey, err := sender.Export(domAuthBoxPSKExpKey, boxaead.SymKeySize)
	if err != nil {
		return nil, err
	}
	defer subtleext.ClearBytes(exportKey)

	header := make([]byte, wire.FixedHeaderSize+len(enc))
	copy(header[:wire.FixedHeaderSize], fh[:])
	copy(header[wire.FixedHeaderSize:], enc)

	aeadKey, aeadNonce, err := boxaead.DeriveBoxKeyNonce(spec.AEAD, header, exportKey)
	if err != nil {
		return nil, err
	}
	defer subtleext.Clear32(&aeadKey)
	defer subtleext.ClearBytes(aeadNonce)

	aadIn := boxaead.BuildSingleAAD(header, aad)
	return boxaead.SealSingle(boxaead.Op{AEADID: spec.AEAD, Key: &aeadKey, Nonce: aeadNonce, AAD: aadIn}, header, plaintext)
}

func validatePSKSealArgs(recipPK *RecipientPublicKey, preSharedKey *PSK, pskID []byte, dst *[PSKSize]byte) error {
	if recipPK == nil || !recipPK.suite.valid() || recipPK.raw == nil {
		return pqc.ErrInvalidKey
	}
	if preSharedKey == nil || !preSharedKey.suite.valid() {
		return pqc.ErrInvalidKey
	}
	if err := preSharedKey.snapshot(dst); err != nil {
		return err
	}
	if recipPK.suite.spec.ID != preSharedKey.suite.spec.ID {
		subtleext.Clear32(dst)
		return pqc.ErrSuiteMismatch
	}
	if len(pskID) == 0 {
		subtleext.Clear32(dst)
		return pqc.ErrInvalidInput
	}
	return nil
}

// Open decrypts and authenticates an authbox/psk ciphertext.
func (k *PSK) Open(recipSK *RecipientPrivateKey, pskID, ciphertext, aad []byte) ([]byte, error) {
	var pskRaw [PSKSize]byte
	defer subtleext.Clear32(&pskRaw)
	if err := k.snapshot(&pskRaw); err != nil {
		return nil, err
	}
	headerLen, err := validatePSKOpenArgs(recipSK, k, pskID, ciphertext)
	if err != nil {
		return nil, err
	}
	spec := recipSK.suite.spec
	header := ciphertext[:headerLen]
	var fh [wire.FixedHeaderSize]byte
	copy(fh[:], header[:wire.FixedHeaderSize])
	info := buildPSKInfo(fh, recipSK.pub.hash, pskID)

	exportKey, err := recipSK.derivePSKExportKey(header[wire.FixedHeaderSize:], info, hpke.PSK{Key: pskRaw[:], ID: pskID})
	if err != nil {
		return nil, err
	}
	defer subtleext.ClearBytes(exportKey)

	aeadKey, aeadNonce, err := boxaead.DeriveBoxKeyNonce(spec.AEAD, header, exportKey)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	defer subtleext.Clear32(&aeadKey)
	defer subtleext.ClearBytes(aeadNonce)

	aadIn := boxaead.BuildSingleAAD(header, aad)
	return boxaead.OpenSingle(boxaead.Op{AEADID: spec.AEAD, Key: &aeadKey, Nonce: aeadNonce, AAD: aadIn}, nil, ciphertext[headerLen:])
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

func validatePSKOpenArgs(recipSK *RecipientPrivateKey, preSharedKey *PSK, pskID, ciphertext []byte) (int, error) {
	if err := recipSK.checkAlive(); err != nil {
		return 0, err
	}
	if preSharedKey == nil || !preSharedKey.suite.valid() {
		return 0, pqc.ErrInvalidKey
	}
	if recipSK.suite.spec.ID != preSharedKey.suite.spec.ID {
		return 0, pqc.ErrSuiteMismatch
	}
	if len(pskID) == 0 {
		return 0, pqc.ErrInvalidInput
	}
	spec := recipSK.suite.spec
	if _, _, err := wire.ValidateSingleHeader(ciphertext, spec.ID); err != nil {
		return 0, err
	}
	headerLen := wire.FixedHeaderSize + spec.EncOrSaltSize
	if len(ciphertext) < headerLen+spec.TagSize {
		return 0, pqc.ErrOpenFailed
	}
	return headerLen, nil
}

func (sk *RecipientPrivateKey) derivePSKExportKey(enc, info []byte, cred hpke.PSK) ([]byte, error) {
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed {
		return nil, pqc.ErrKeyDestroyed
	}
	if sk.raw == nil {
		return nil, pqc.ErrInvalidKey
	}
	s := hpke.Suite{KDF: sk.suite.kdf, AEAD: hpke.ExportOnly()}
	r, err := s.NewRecipientPSK(enc, sk.raw, cred, info)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	defer r.Destroy()
	key, err := r.Export(domAuthBoxPSKExpKey, boxaead.SymKeySize)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	return key, nil
}

func encodeGPQK(kind pqc.KeyKind, suiteID pqc.SuiteID, raw []byte) []byte {
	hdr := wire.EncodeKeyHeader(wire.KeyHeader{
		Version: pqc.WireVersion,
		KeyKind: kind,
		SuiteID: suiteID,
	})
	out := make([]byte, wire.KeyHeaderSize+len(raw))
	copy(out[:wire.KeyHeaderSize], hdr[:])
	copy(out[wire.KeyHeaderSize:], raw)
	return out
}
