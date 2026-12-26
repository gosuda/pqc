// Package sealbox provides anonymous-sender, recipient-authenticated post-quantum
// public-key encryption (single-shot and STREAM) built on HPKE ExportOnly + CMT-4 AEAD.
package sealbox

import (
	"crypto"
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
	// DefaultChunkSize is the default sealstream plaintext chunk size (64 KiB).
	DefaultChunkSize = 64 * 1024

	domSealBoxInfo      = "gosuda.pqc.sealbox.v1"
	domSealBoxExportKey = "gosuda.pqc.sealbox.key.v1"
	domSealStreamExpKey = "gosuda.pqc.sealstream.key.v1"
)

// Suite represents a validated sealbox cryptographic suite.
type Suite struct {
	spec pqc.SuiteSpec
	kem  hpke.KEM
	kdf  hpke.KDF
}

// SuiteXWingAEGIS256 returns suite 0x0101 (X-Wing + SHAKE256 + AEGIS-256-CMT).
func SuiteXWingAEGIS256() Suite { return mustTier1Suite(pqc.SuiteSealBoxXWingAEGIS256) }

// SuiteXWingXChaCha returns suite 0x0102 (X-Wing + SHAKE256 + XChaCha20-Poly1305-CTX).
func SuiteXWingXChaCha() Suite { return mustTier1Suite(pqc.SuiteSealBoxXWingXChaCha) }

// SuiteXWingAES256GCM returns suite 0x0103 (X-Wing + HKDF-SHA256 + AES-256-GCM-CTX).
func SuiteXWingAES256GCM() Suite { return mustTier1Suite(pqc.SuiteSealBoxXWingAES256GCM) }

// SuiteMLKEM768P256AESGCM returns suite 0x0104 (MLKEM768-P256 + HKDF-SHA256 + AES-256-GCM-CTX).
func SuiteMLKEM768P256AESGCM() Suite { return mustTier1Suite(pqc.SuiteSealBoxMLKEM768P256AESGCM) }

// SuiteMLKEM1024P384AESGCM returns suite 0x0105 (MLKEM1024-P384 + HKDF-SHA384 + AES-256-GCM-CTX).
func SuiteMLKEM1024P384AESGCM() Suite { return mustTier1Suite(pqc.SuiteSealBoxMLKEM1024P384AES) }

// SuiteByID looks up a built-in Tier 1 sealbox suite by SuiteID.
func SuiteByID(id pqc.SuiteID) (Suite, error) {
	spec, ok := pqc.LookupSuiteSpec(id)
	if !ok || spec.SingleKind != pqc.KindSealBox {
		return Suite{}, pqc.ErrUnsupportedSuite
	}
	kem, err := hpke.NewBuiltInKEM(spec.KEMAlgID)
	if err != nil {
		return Suite{}, err
	}
	return NewValidatedSuite(id, kem)
}

func mustTier1Suite(id pqc.SuiteID) Suite {
	s, err := SuiteByID(id)
	if err != nil {
		panic("sealbox: invalid built-in suite")
	}
	return s
}

// NewValidatedSuite binds an HPKE KEM implementation to specID after verifying exact metadata alignment
// against the immutable root SuiteSpec table.
func NewValidatedSuite(specID pqc.SuiteID, kem hpke.KEM) (Suite, error) {
	spec, ok := pqc.LookupSuiteSpec(specID)
	if !ok || spec.SingleKind != pqc.KindSealBox {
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

// PublicKey is an immutable recipient public key bound to a sealbox Suite.
type PublicKey struct {
	suite Suite
	raw   *hpke.PublicKey
	hash  [64]byte
}

func newPublicKey(s Suite, raw *hpke.PublicKey) *PublicKey {
	pkBytes := raw.Bytes()
	return &PublicKey{
		suite: s,
		raw:   raw,
		hash:  keccak.SumSHA3512(pkBytes),
	}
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
	return pk.suite.spec.ID
}

// MarshalBinary encodes pk in GPQK tagged binary format (KeyKindSealPK = 0x01).
func (pk *PublicKey) MarshalBinary() ([]byte, error) {
	if pk == nil || !pk.suite.valid() || pk.raw == nil {
		return nil, pqc.ErrInvalidKey
	}
	raw := pk.raw.Bytes()
	hdr := wire.EncodeKeyHeader(wire.KeyHeader{
		Version: pqc.WireVersion,
		KeyKind: pqc.KeyKindSealPK,
		SuiteID: pk.suite.spec.ID,
	})
	out := make([]byte, wire.KeyHeaderSize+len(raw))
	copy(out[:wire.KeyHeaderSize], hdr[:])
	copy(out[wire.KeyHeaderSize:], raw)
	return out, nil
}

// Equal reports whether x is a sealbox.PublicKey with identical SuiteID and key material.
func (pk *PublicKey) Equal(x crypto.PublicKey) bool {
	other, ok := x.(*PublicKey)
	if !ok || pk == nil || other == nil || pk.raw == nil || other.raw == nil {
		return false
	}
	return pk.suite.spec.ID == other.suite.spec.ID && pk.raw.Equal(other.raw)
}

// UnmarshalPublicKey parses a GPQK-encoded sealbox public key for suite s.
func (s Suite) UnmarshalPublicKey(encoded []byte) (*PublicKey, error) {
	if !s.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	rawBytes, err := wire.DecodeKeyHeader(encoded, pqc.KeyKindSealPK, s.spec.ID)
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
	return newPublicKey(s, raw), nil
}

// PrivateKey is a recipient private key bound to a sealbox Suite with concurrent-safe Destroy().
type PrivateKey struct {
	mu sync.RWMutex
	// +checklocks:mu
	destroyed bool
	suite     Suite
	// +checklocks:mu
	raw *hpke.PrivateKey
	pub *PublicKey
}

// GenerateKey generates a fresh sealbox recipient keypair for suite s.
func GenerateKey(s Suite) (*PrivateKey, error) {
	if !s.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	raw, err := s.kem.GenerateKey()
	if err != nil {
		return nil, err
	}
	return &PrivateKey{
		suite: s,
		raw:   raw,
		pub:   newPublicKey(s, raw.PublicKey()),
	}, nil
}

// UnmarshalPrivateKey parses a GPQK-encoded sealbox private key for suite s.
func (s Suite) UnmarshalPrivateKey(encoded []byte) (*PrivateKey, error) {
	if !s.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	rawBytes, err := wire.DecodeKeyHeader(encoded, pqc.KeyKindSealSK, s.spec.ID)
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
	return &PrivateKey{
		suite: s,
		raw:   raw,
		pub:   newPublicKey(s, raw.PublicKey()),
	}, nil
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
	return sk.suite.spec.ID
}

// PublicKey returns the immutable recipient PublicKey corresponding to sk.
func (sk *PrivateKey) PublicKey() *PublicKey {
	if sk == nil {
		return nil
	}
	return sk.pub
}

// MarshalBinary encodes sk in GPQK tagged binary format (KeyKindSealSK = 0x02).
func (sk *PrivateKey) MarshalBinary() ([]byte, error) {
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
	hdr := wire.EncodeKeyHeader(wire.KeyHeader{
		Version: pqc.WireVersion,
		KeyKind: pqc.KeyKindSealSK,
		SuiteID: sk.suite.spec.ID,
	})
	out := make([]byte, wire.KeyHeaderSize+len(rawBytes))
	copy(out[:wire.KeyHeaderSize], hdr[:])
	copy(out[wire.KeyHeaderSize:], rawBytes)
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

func buildHPKEInfo(fixedHeader [wire.FixedHeaderSize]byte, pkHash [64]byte) []byte {
	info := make([]byte, 0, len(domSealBoxInfo)+wire.FixedHeaderSize+len(pkHash))
	info = append(info, domSealBoxInfo...)
	info = append(info, fixedHeader[:]...)
	return append(info, pkHash[:]...)
}

// Seal encrypts plaintext to recipient pk using HPKE ExportOnly + CMT-4 AEAD.
func Seal(pk *PublicKey, plaintext, aad []byte) ([]byte, error) {
	if pk == nil || !pk.suite.valid() || pk.raw == nil {
		return nil, pqc.ErrInvalidKey
	}
	spec := pk.suite.spec
	fh := wire.EncodeFixedHeader(wire.FixedHeader{
		Version: pqc.WireVersion,
		Kind:    pqc.KindSealBox,
		SuiteID: spec.ID,
		Flags:   spec.RequiredFlags,
	})
	info := buildHPKEInfo(fh, pk.hash)
	enc, sender, err := hpke.NewSender(pk.raw, pk.suite.kdf, hpke.ExportOnly(), info)
	if err != nil {
		return nil, err
	}
	defer sender.Destroy()

	exportKey, err := sender.Export(domSealBoxExportKey, boxaead.SymKeySize)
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

// Open decrypts and authenticates a single-shot sealbox ciphertext using recipient private key sk.
func Open(sk *PrivateKey, ciphertext, aad []byte) ([]byte, error) {
	if err := sk.checkAlive(); err != nil {
		return nil, err
	}
	spec := sk.suite.spec
	if _, _, err := wire.ValidateSingleHeader(ciphertext, spec.ID); err != nil {
		return nil, err
	}
	headerLen := wire.FixedHeaderSize + spec.EncOrSaltSize
	if len(ciphertext) < headerLen+spec.TagSize {
		return nil, pqc.ErrOpenFailed
	}
	header := ciphertext[:headerLen]
	enc := header[wire.FixedHeaderSize:]
	body := ciphertext[headerLen:]

	var fh [wire.FixedHeaderSize]byte
	copy(fh[:], header[:wire.FixedHeaderSize])
	info := buildHPKEInfo(fh, sk.pub.hash)

	exportKey, err := sk.deriveExportKey(enc, info, domSealBoxExportKey)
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
	return boxaead.OpenSingle(boxaead.Op{AEADID: spec.AEAD, Key: &aeadKey, Nonce: aeadNonce, AAD: aadIn}, nil, body)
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

func (sk *PrivateKey) deriveExportKey(enc, info []byte, exportLabel string) ([]byte, error) {
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed {
		return nil, pqc.ErrKeyDestroyed
	}
	if sk.raw == nil {
		return nil, pqc.ErrInvalidKey
	}
	r, err := hpke.Suite{KDF: sk.suite.kdf, AEAD: hpke.ExportOnly()}.NewRecipient(enc, sk.raw, info)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	defer r.Destroy()
	key, err := r.Export(exportLabel, boxaead.SymKeySize)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	return key, nil
}
