package authbox

import (
	"crypto"
	"crypto/rand"
	"crypto/subtle"
	"encoding/binary"
	"sync"

	"gosuda.org/pqc"
	"gosuda.org/pqc/hpke"
	"gosuda.org/pqc/internal/boxaead"
	"gosuda.org/pqc/internal/keccak"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/internal/wire"
	"gosuda.org/pqc/sign/hybrid/mldsaed25519"
	"gosuda.org/pqc/sign/hybrid/mldsaed448"
)

const (
	domSenderID = "gosuda.pqc.id.sig.v1"
	domRecipID  = "gosuda.pqc.id.kem.v1"
)

// SignerDesc describes a pluggable signature algorithm bound into an authbox Suite.
type SignerDesc struct {
	ID                uint16
	Name              string
	PublicKeySize     int
	PrivateKeySize    int
	SignatureSize     int
	GenerateKey       func() (crypto.Signer, error)
	NewPublicKey      func(b []byte) (crypto.PublicKey, error)
	NewPrivateKey     func(b []byte) (crypto.Signer, error)
	PublicKeyBytes    func(pk crypto.PublicKey) ([]byte, error)
	PrivateKeyBytes   func(sk crypto.Signer) ([]byte, error)
	DestroyPrivateKey func(sk crypto.Signer)
	Sign              func(sk crypto.Signer, msg []byte, opts *pqc.SignOptions) ([]byte, error)
	Verify            func(pk crypto.PublicKey, msg, sig []byte, opts *pqc.SignOptions) error
}

// Suite represents a validated authbox cryptographic suite combining a KEM, KDF, AEAD, and Signature.
type Suite struct {
	spec pqc.SuiteSpec
	kem  hpke.KEM
	kdf  hpke.KDF
	sig  SignerDesc
}

// SuiteMLDSA65Ed25519XWing returns suite 0x0201 (ML-DSA-65+Ed25519 + X-Wing + SHAKE256 + AEGIS-256-CMT).
func SuiteMLDSA65Ed25519XWing() Suite { return mustTier1Suite(pqc.SuiteAuthBoxMLDSA65Ed25519XWing) }

// SuiteMLDSA87Ed448MLKEM1024 returns suite 0x0202 (ML-DSA-87+Ed448 + MLKEM1024-P384 + HKDF-SHA384 + AES-256-GCM-CTX).
func SuiteMLDSA87Ed448MLKEM1024() Suite { return mustTier1Suite(pqc.SuiteAuthBoxMLDSA87Ed448MLKEM1024) }

type sigKeyBytesDestroyer interface {
	Bytes() []byte
	Destroy()
}

type pubKeyBytes interface {
	Bytes() []byte
}

func extractSigPKBytes(pk crypto.PublicKey) ([]byte, error) {
	k, ok := pk.(pubKeyBytes)
	if !ok {
		return nil, pqc.ErrInvalidKey
	}
	return k.Bytes(), nil
}

func extractSigSKBytes(sk crypto.Signer) ([]byte, error) {
	k, ok := sk.(sigKeyBytesDestroyer)
	if !ok {
		return nil, pqc.ErrInvalidKey
	}
	b := k.Bytes()
	if b == nil {
		return nil, pqc.ErrKeyDestroyed
	}
	return b, nil
}

func destroySigKey(sk crypto.Signer) {
	if k, ok := sk.(sigKeyBytesDestroyer); ok {
		k.Destroy()
	}
}

func signRand(sk crypto.Signer, msg []byte, opts *pqc.SignOptions) ([]byte, error) {
	return sk.Sign(rand.Reader, msg, opts)
}

type compositeSpec struct {
	id      uint16
	name    string
	pkSize  int
	skSize  int
	sigSize int
	gen     func() (crypto.Signer, error)
	parsePK func([]byte) (crypto.PublicKey, error)
	parseSK func([]byte) (crypto.Signer, error)
	verify  func(crypto.PublicKey, []byte, []byte, *pqc.SignOptions) error
}

func buildSignerDesc(c compositeSpec) SignerDesc {
	return SignerDesc{
		ID:                c.id,
		Name:              c.name,
		PublicKeySize:     c.pkSize,
		PrivateKeySize:    c.skSize,
		SignatureSize:     c.sigSize,
		GenerateKey:       c.gen,
		NewPublicKey:      c.parsePK,
		NewPrivateKey:     c.parseSK,
		PublicKeyBytes:    extractSigPKBytes,
		PrivateKeyBytes:   extractSigSKBytes,
		DestroyPrivateKey: destroySigKey,
		Sign:              signRand,
		Verify:            c.verify,
	}
}

func makeTypedVerifier[K any](fn func(K, []byte, []byte, *pqc.SignOptions) error) func(crypto.PublicKey, []byte, []byte, *pqc.SignOptions) error {
	return func(pk crypto.PublicKey, msg, sig []byte, opts *pqc.SignOptions) error {
		k, ok := pk.(K)
		if !ok {
			return pqc.ErrInvalidKey
		}
		return fn(k, msg, sig, opts)
	}
}

// MLDSA65Ed25519Signer returns the built-in SignerDesc for LAMPS composite ML-DSA-65+Ed25519 (0x0011).
func MLDSA65Ed25519Signer() SignerDesc {
	return buildSignerDesc(compositeSpec{
		id:      pqc.SigIDMLDSA65Ed25519,
		name:    "ML-DSA-65+Ed25519",
		pkSize:  mldsaed25519.PublicKeySize,
		skSize:  mldsaed25519.SeedSize,
		sigSize: mldsaed25519.SignatureSize,
		gen:     func() (crypto.Signer, error) { return mldsaed25519.GenerateKey() },
		parsePK: func(b []byte) (crypto.PublicKey, error) { return mldsaed25519.NewPublicKey(b) },
		parseSK: func(b []byte) (crypto.Signer, error) { return mldsaed25519.NewPrivateKey(b) },
		verify:  makeTypedVerifier(mldsaed25519.Verify),
	})
}

// MLDSA87Ed448Signer returns the built-in SignerDesc for LAMPS composite ML-DSA-87+Ed448 (0x0012).
func MLDSA87Ed448Signer() SignerDesc {
	return buildSignerDesc(compositeSpec{
		id:      pqc.SigIDMLDSA87Ed448,
		name:    "ML-DSA-87+Ed448",
		pkSize:  mldsaed448.PublicKeySize,
		skSize:  mldsaed448.SeedSize,
		sigSize: mldsaed448.SignatureSize,
		gen:     func() (crypto.Signer, error) { return mldsaed448.GenerateKey() },
		parsePK: func(b []byte) (crypto.PublicKey, error) { return mldsaed448.NewPublicKey(b) },
		parseSK: func(b []byte) (crypto.Signer, error) { return mldsaed448.NewPrivateKey(b) },
		verify:  makeTypedVerifier(mldsaed448.Verify),
	})
}

// SuiteByID looks up a built-in Tier 1 authbox suite by SuiteID.
func SuiteByID(id pqc.SuiteID) (Suite, error) {
	switch id {
	case pqc.SuiteAuthBoxMLDSA65Ed25519XWing:
		return NewValidatedSuite(id, hpke.XWing(), MLDSA65Ed25519Signer())
	case pqc.SuiteAuthBoxMLDSA87Ed448MLKEM1024:
		return NewValidatedSuite(id, hpke.MLKEM1024P384(), MLDSA87Ed448Signer())
	default:
		return Suite{}, pqc.ErrUnsupportedSuite
	}
}

func mustTier1Suite(id pqc.SuiteID) Suite {
	s, err := SuiteByID(id)
	if err != nil {
		panic("authbox: invalid built-in suite")
	}
	return s
}

// NewValidatedSuite constructs an authbox Suite after verifying that kem and sig strictly match
// the immutable SuiteSpec registered under specID.
func NewValidatedSuite(specID pqc.SuiteID, kem hpke.KEM, sig SignerDesc) (Suite, error) {
	spec, ok := pqc.LookupSuiteSpec(specID)
	if !ok || spec.SingleKind != pqc.KindAuthBox {
		return Suite{}, pqc.ErrUnsupportedSuite
	}
	if err := validateSuiteComponents(spec, kem, sig); err != nil {
		return Suite{}, err
	}
	kdf, err := hpke.NewKDF(spec.KDFAlgID)
	if err != nil {
		return Suite{}, err
	}
	if _, err := boxaead.TagSize(spec.AEAD); err != nil {
		return Suite{}, err
	}
	return Suite{spec: spec, kem: kem, kdf: kdf, sig: sig}, nil
}

func validateSuiteComponents(spec pqc.SuiteSpec, kem hpke.KEM, sig SignerDesc) error {
	if !kemMatchesSpec(spec, kem) || !sigMatchesSpec(spec, sig) {
		return pqc.ErrSuiteMismatch
	}
	if !sigCallbacksComplete(sig) {
		return pqc.ErrInvalidInput
	}
	return nil
}

func kemMatchesSpec(spec pqc.SuiteSpec, kem hpke.KEM) bool {
	return kem.ID() == spec.KEMAlgID && kem.PublicKeySize() == spec.KEMPKSize &&
		kem.PrivateKeySize() == spec.KEMSKSize && kem.EncSize() == spec.EncOrSaltSize &&
		kem.SharedSecretSize() == 32
}

func sigMatchesSpec(spec pqc.SuiteSpec, sig SignerDesc) bool {
	return sig.ID == spec.SigAlgID && sig.PublicKeySize == spec.SigPKSize &&
		sig.PrivateKeySize == spec.SigSKSize && sig.SignatureSize == spec.SigSize
}

func sigCallbacksComplete(sig SignerDesc) bool {
	return sig.GenerateKey != nil && sig.NewPublicKey != nil && sig.NewPrivateKey != nil &&
		sig.PublicKeyBytes != nil && sig.PrivateKeyBytes != nil && sig.Sign != nil && sig.Verify != nil
}

func (s Suite) valid() bool { return s.spec.ID != 0 && s.kem.ID() != 0 && s.sig.ID != 0 }

// ID returns the 16-bit SuiteID of s.
func (s Suite) ID() pqc.SuiteID { return s.spec.ID }

// Name returns the canonical suite name.
func (s Suite) Name() string { return s.spec.Name }

// Spec returns the immutable SuiteSpec metadata for s.
func (s Suite) Spec() pqc.SuiteSpec { return s.spec }

func computeTypedID(domain string, algID uint16, pkBytes []byte) [64]byte {
	var idBuf [2]byte
	binary.BigEndian.PutUint16(idBuf[:], algID)
	h := keccak.NewSHA3512()
	h.Write([]byte(domain))
	h.Write(idBuf[:])
	h.Write(pkBytes)
	var out [64]byte
	h.Read(out[:])
	h.Zeroize()
	return out
}

// VerifyKey is an immutable sender signature verification key (KeyKindAuthVK = 0x03).
type VerifyKey struct {
	suite    Suite
	raw      crypto.PublicKey
	rawBytes []byte
	senderID [64]byte
}

func newVerifyKey(s Suite, raw crypto.PublicKey) (*VerifyKey, error) {
	if raw == nil {
		return nil, pqc.ErrInvalidKey
	}
	b, err := s.sig.PublicKeyBytes(raw)
	if err != nil || len(b) != s.spec.SigPKSize {
		return nil, pqc.ErrInvalidKey
	}
	cp := append([]byte(nil), b...)
	return &VerifyKey{
		suite:    s,
		raw:      raw,
		rawBytes: cp,
		senderID: computeTypedID(domSenderID, s.spec.SigAlgID, cp),
	}, nil
}

// Suite returns the Suite bound to vk.
func (vk *VerifyKey) Suite() Suite {
	if vk == nil {
		return Suite{}
	}
	return vk.suite
}

// SuiteID returns the SuiteID bound to vk.
func (vk *VerifyKey) SuiteID() pqc.SuiteID {
	if vk == nil {
		return 0
	}
	return vk.suite.spec.ID
}

// MarshalBinary encodes vk in GPQK tagged binary format (KeyKindAuthVK = 0x03).
func (vk *VerifyKey) MarshalBinary() ([]byte, error) {
	if vk == nil || !vk.suite.valid() || vk.raw == nil {
		return nil, pqc.ErrInvalidKey
	}
	return encodeGPQK(pqc.KeyKindAuthVK, vk.suite.spec.ID, vk.rawBytes), nil
}

// Equal reports whether x is a VerifyKey with the same SuiteID and bytes.
func (vk *VerifyKey) Equal(x crypto.PublicKey) bool {
	other, ok := x.(*VerifyKey)
	if !ok || vk == nil || other == nil || !vk.suite.valid() || vk.raw == nil || other.raw == nil || vk.suite.spec.ID != other.suite.spec.ID {
		return false
	}
	return subtle.ConstantTimeCompare(vk.rawBytes, other.rawBytes) == 1
}

// UnmarshalVerifyKey parses a GPQK-tagged sender VerifyKey for suite s.
func (s Suite) UnmarshalVerifyKey(encoded []byte) (*VerifyKey, error) {
	if !s.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	rawBytes, err := wire.DecodeKeyHeader(encoded, pqc.KeyKindAuthVK, s.spec.ID)
	if err != nil {
		return nil, err
	}
	if len(rawBytes) != s.spec.SigPKSize {
		return nil, pqc.ErrInvalidKey
	}
	raw, err := s.sig.NewPublicKey(rawBytes)
	if err != nil {
		return nil, err
	}
	return newVerifyKey(s, raw)
}

// SigningKey is a sender private signing key (KeyKindAuthSK = 0x04) with concurrent-safe Destroy().
type SigningKey struct {
	mu sync.RWMutex
	// +checklocks:mu
	destroyed bool
	suite     Suite
	// +checklocks:mu
	raw crypto.Signer
	vk  *VerifyKey
}

// GenerateSigningKey generates a fresh sender signing keypair for suite s.
func GenerateSigningKey(s Suite) (*SigningKey, error) {
	if !s.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	raw, err := s.sig.GenerateKey()
	if err != nil {
		return nil, err
	}
	if raw == nil {
		return nil, pqc.ErrInvalidKey
	}
	vk, err := newVerifyKey(s, raw.Public())
	if err != nil {
		if s.sig.DestroyPrivateKey != nil {
			s.sig.DestroyPrivateKey(raw)
		}
		return nil, err
	}
	return &SigningKey{suite: s, raw: raw, vk: vk}, nil
}

// UnmarshalSigningKey parses a GPQK-tagged sender SigningKey for suite s.
func (s Suite) UnmarshalSigningKey(encoded []byte) (*SigningKey, error) {
	if !s.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	rawBytes, err := wire.DecodeKeyHeader(encoded, pqc.KeyKindAuthSK, s.spec.ID)
	if err != nil {
		return nil, err
	}
	if len(rawBytes) != s.spec.SigSKSize {
		return nil, pqc.ErrInvalidKey
	}
	raw, err := s.sig.NewPrivateKey(rawBytes)
	if err != nil {
		return nil, err
	}
	if raw == nil {
		return nil, pqc.ErrInvalidKey
	}
	vk, err := newVerifyKey(s, raw.Public())
	if err != nil {
		if s.sig.DestroyPrivateKey != nil {
			s.sig.DestroyPrivateKey(raw)
		}
		return nil, err
	}
	return &SigningKey{suite: s, raw: raw, vk: vk}, nil
}

// Suite returns the Suite bound to sk.
func (sk *SigningKey) Suite() Suite {
	if sk == nil {
		return Suite{}
	}
	return sk.suite
}

// SuiteID returns the SuiteID bound to sk.
func (sk *SigningKey) SuiteID() pqc.SuiteID {
	if sk == nil {
		return 0
	}
	return sk.suite.spec.ID
}

// VerifyKey returns the immutable public VerifyKey corresponding to sk.
func (sk *SigningKey) VerifyKey() *VerifyKey {
	if sk == nil {
		return nil
	}
	return sk.vk
}

// MarshalBinary encodes sk in GPQK tagged binary format (KeyKindAuthSK = 0x04).
func (sk *SigningKey) MarshalBinary() ([]byte, error) {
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
	rawBytes, err := sk.suite.sig.PrivateKeyBytes(sk.raw)
	if err != nil {
		return nil, err
	}
	defer subtleext.ClearBytes(rawBytes)
	return encodeGPQK(pqc.KeyKindAuthSK, sk.suite.spec.ID, rawBytes), nil
}

// Destroy wipes private signing key material from sk.
func (sk *SigningKey) Destroy() {
	if sk == nil {
		return
	}
	sk.mu.Lock()
	defer sk.mu.Unlock()
	if sk.destroyed {
		return
	}
	if sk.raw != nil && sk.suite.sig.DestroyPrivateKey != nil {
		sk.suite.sig.DestroyPrivateKey(sk.raw)
	}
	sk.raw = nil
	sk.destroyed = true
}

// Equal reports whether x is a SigningKey with the same SuiteID and secret material.
func (sk *SigningKey) Equal(x crypto.PrivateKey) bool {
	other, ok := x.(*SigningKey)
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

func (sk *SigningKey) checkAlive() error {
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

func (sk *SigningKey) signWithContext(ctxStr string, digest []byte) ([]byte, error) {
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
	return sk.suite.sig.Sign(sk.raw, digest, &pqc.SignOptions{Context: ctxStr})
}

// RecipientPublicKey is an immutable recipient KEM public key (KeyKindAuthRecipPK = 0x06),
// cryptographically domain-separated from sealbox keys.
type RecipientPublicKey struct {
	suite   Suite
	raw     *hpke.PublicKey
	recipID [64]byte
}

func newRecipientPublicKey(s Suite, raw *hpke.PublicKey) *RecipientPublicKey {
	pkBytes := raw.Bytes()
	return &RecipientPublicKey{
		suite:   s,
		raw:     raw,
		recipID: computeTypedID(domRecipID, s.spec.KEMAlgID, pkBytes),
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

// MarshalBinary encodes pk in GPQK tagged binary format (KeyKindAuthRecipPK = 0x06).
func (pk *RecipientPublicKey) MarshalBinary() ([]byte, error) {
	if pk == nil || !pk.suite.valid() || pk.raw == nil {
		return nil, pqc.ErrInvalidKey
	}
	return encodeGPQK(pqc.KeyKindAuthRecipPK, pk.suite.spec.ID, pk.raw.Bytes()), nil
}

// Equal reports whether x is a RecipientPublicKey with the same SuiteID and bytes.
func (pk *RecipientPublicKey) Equal(x crypto.PublicKey) bool {
	other, ok := x.(*RecipientPublicKey)
	if !ok || pk == nil || other == nil || pk.raw == nil || other.raw == nil {
		return false
	}
	return pk.suite.spec.ID == other.suite.spec.ID && pk.raw.Equal(other.raw)
}

// UnmarshalRecipientPublicKey parses a GPQK-tagged RecipientPublicKey for suite s.
func (s Suite) UnmarshalRecipientPublicKey(encoded []byte) (*RecipientPublicKey, error) {
	if !s.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	rawBytes, err := wire.DecodeKeyHeader(encoded, pqc.KeyKindAuthRecipPK, s.spec.ID)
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

// RecipientPrivateKey is a recipient KEM private key (KeyKindAuthRecipSK = 0x07).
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

// UnmarshalRecipientPrivateKey parses a GPQK-tagged RecipientPrivateKey for suite s.
func (s Suite) UnmarshalRecipientPrivateKey(encoded []byte) (*RecipientPrivateKey, error) {
	if !s.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	rawBytes, err := wire.DecodeKeyHeader(encoded, pqc.KeyKindAuthRecipSK, s.spec.ID)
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

// MarshalBinary encodes sk in GPQK tagged binary format (KeyKindAuthRecipSK = 0x07).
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
	return encodeGPQK(pqc.KeyKindAuthRecipSK, sk.suite.spec.ID, rawBytes), nil
}

// Destroy wipes private KEM key material from sk.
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

// Equal reports whether x is a RecipientPrivateKey with the same SuiteID and secret material.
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

func (sk *RecipientPrivateKey) deriveExportKey(enc, info []byte, exportLabel string) ([]byte, error) {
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
