package authbox

import (
	"crypto"
	"crypto/rand"
	"crypto/subtle"
	"sync"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/cascade"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/internal/wire"
	"gosuda.org/pqc/kem/mlkem"
	"gosuda.org/pqc/sign/hybrid/mldsaed448"
)

// signerDesc describes a signature backend bound into an authbox Suite.
type signerDesc struct {
	id                pqc.SigAlgID
	name              string
	publicKeySize     int
	privateKeySize    int
	signatureSize     int
	generateKey       func() (crypto.Signer, error)
	newPublicKey      func(b []byte) (crypto.PublicKey, error)
	newPrivateKey     func(b []byte) (crypto.Signer, error)
	publicKeyBytes    func(pk crypto.PublicKey) ([]byte, error)
	privateKeyBytes   func(sk crypto.Signer) ([]byte, error)
	destroyPrivateKey func(sk crypto.Signer)
	sign              func(sk crypto.Signer, msg []byte, opts *pqc.SignOptions) ([]byte, error)
	verify            func(pk crypto.PublicKey, msg, sig []byte, opts *pqc.SignOptions) error
}

// Suite represents a validated serial cascaded authbox suite combining a classical + PQ KEM cascade,
// CMT-4 AEAD DEM, and hybrid post-quantum signature scheme.
type Suite struct {
	prof cascade.Profile
	sig  signerDesc
}

func mlkem1024Stage() pqc.StageKEM {
	params := mlkem.MLKEM1024()
	return pqc.StageKEM{
		Name:           params.String(),
		SeedSize:       mlkem.SeedSize,
		PublicKeySize:  params.PublicKeySize(),
		CiphertextSize: params.CiphertextSize(),
		SharedKeySize:  params.SharedKeySize(),
		DerivePublicKey: func(seed []byte) ([]byte, error) {
			sk, err := mlkem.NewPrivateKey(params, seed)
			if err != nil {
				return nil, err
			}
			defer sk.Destroy()
			return sk.PublicKey().Bytes(), nil
		},
		ExpandPrivateKey: func(seed []byte) (any, error) {
			return mlkem.NewPrivateKey(params, seed)
		},
		DestroyPrivateKey: func(sk any) {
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

type pubKeyBytes interface {
	Bytes() []byte
}

type seedKeyGetter interface {
	Seed() ([]byte, error)
}

type legacyBytesGetter interface {
	Bytes() []byte
}

type destroyer interface {
	Destroy()
}

func extractSigPKBytes(pk crypto.PublicKey) ([]byte, error) {
	k, ok := pk.(pubKeyBytes)
	if !ok {
		return nil, pqc.ErrInvalidKey
	}
	return k.Bytes(), nil
}

func extractSigSKBytes(sk crypto.Signer) ([]byte, error) {
	if s, ok := sk.(seedKeyGetter); ok {
		return s.Seed()
	}
	if b, ok := sk.(legacyBytesGetter); ok {
		raw := b.Bytes()
		if raw == nil {
			return nil, pqc.ErrKeyDestroyed
		}
		return raw, nil
	}
	return nil, pqc.ErrInvalidKey
}

func destroySigKey(sk crypto.Signer) {
	if k, ok := sk.(destroyer); ok {
		k.Destroy()
	}
}

func signRand(sk crypto.Signer, msg []byte, opts *pqc.SignOptions) ([]byte, error) {
	return sk.Sign(rand.Reader, msg, opts)
}

func mldsa87Ed448Signer() signerDesc {
	return signerDesc{
		id:                pqc.SigIDMLDSA87Ed448,
		name:              "ML-DSA-87+Ed448",
		publicKeySize:     mldsaed448.PublicKeySize,
		privateKeySize:    mldsaed448.SeedSize,
		signatureSize:     mldsaed448.SignatureSize,
		generateKey:       func() (crypto.Signer, error) { return mldsaed448.GenerateKey() },
		newPublicKey:      func(b []byte) (crypto.PublicKey, error) { return mldsaed448.NewPublicKey(b) },
		newPrivateKey:     func(b []byte) (crypto.Signer, error) { return mldsaed448.NewPrivateKey(b) },
		publicKeyBytes:    extractSigPKBytes,
		privateKeyBytes:   extractSigSKBytes,
		destroyPrivateKey: destroySigKey,
		sign:              signRand,
		verify: func(pk crypto.PublicKey, msg, sig []byte, opts *pqc.SignOptions) error {
			k, ok := pk.(*mldsaed448.PublicKey)
			if !ok {
				return pqc.ErrInvalidKey
			}
			return mldsaed448.Verify(k, msg, sig, opts)
		},
	}
}

func signerForAlgID(sig pqc.SigAlgID) (signerDesc, error) {
	switch sig {
	case pqc.SigIDMLDSA87Ed448:
		return mldsa87Ed448Signer(), nil
	default:
		return signerDesc{}, pqc.ErrUnsupportedSuite
	}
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
		sig: mldsa87Ed448Signer(),
	}
}

// SuiteMLDSA87Ed448X448MLKEM1024 returns the default root authbox suite 0x0211.
func SuiteMLDSA87Ed448X448MLKEM1024() Suite {
	return builtInSuite(pqc.SuiteAuthBoxMLDSA87Ed448X448MLKEM1024)
}

// SuiteMLDSA87Ed448P384MLKEM1024 returns the NIST/FIPS root authbox suite 0x0212.
func SuiteMLDSA87Ed448P384MLKEM1024() Suite {
	return builtInSuite(pqc.SuiteAuthBoxMLDSA87Ed448P384MLKEM1024)
}

// SuiteMLDSA87Ed448P521MLKEM1024 returns root authbox suite 0x0213.
func SuiteMLDSA87Ed448P521MLKEM1024() Suite {
	return builtInSuite(pqc.SuiteAuthBoxMLDSA87Ed448P521MLKEM1024)
}

// SuiteByID looks up a built-in Tier 1 serial cascaded authbox suite by SuiteID.
func SuiteByID(id pqc.SuiteID) (Suite, error) {
	switch id {
	case pqc.SuiteAuthBoxMLDSA87Ed448X448MLKEM1024:
		return SuiteMLDSA87Ed448X448MLKEM1024(), nil
	case pqc.SuiteAuthBoxMLDSA87Ed448P384MLKEM1024:
		return SuiteMLDSA87Ed448P384MLKEM1024(), nil
	case pqc.SuiteAuthBoxMLDSA87Ed448P521MLKEM1024:
		return SuiteMLDSA87Ed448P521MLKEM1024(), nil
	default:
		return Suite{}, pqc.ErrUnsupportedSuite
	}
}

// NewCascadedSuite constructs a validated 2-stage or 3-stage serial cascaded authbox Suite
// against the immutable root SuiteSpec table without any global registration.
func NewCascadedSuite(spec pqc.SuiteSpec, sig pqc.SigAlgID, classical pqc.ClassicalKEMID, aead pqc.AEADID, stages ...pqc.StageKEM) (Suite, error) {
	sd, err := signerForAlgID(sig)
	if err != nil {
		return Suite{}, err
	}
	return newCascadedSuiteWithSigner(spec, sd, classical, aead, stages...)
}

func newCascadedSuiteWithSigner(spec pqc.SuiteSpec, sd signerDesc, classical pqc.ClassicalKEMID, aead pqc.AEADID, stages ...pqc.StageKEM) (Suite, error) {
	regSpec, ok := pqc.LookupSuiteSpec(spec.ID)
	if !ok || regSpec.SingleKind != pqc.KindAuthBox {
		return Suite{}, pqc.ErrUnsupportedSuite
	}
	if regSpec != spec {
		return Suite{}, pqc.ErrSuiteMismatch
	}
	if sd.id != regSpec.SigAlgID || sd.publicKeySize != regSpec.SigPKSize ||
		sd.privateKeySize != regSpec.SigSKSize || sd.signatureSize != regSpec.SigSize {
		return Suite{}, pqc.ErrSuiteMismatch
	}
	if sd.generateKey == nil || sd.newPublicKey == nil || sd.newPrivateKey == nil ||
		sd.publicKeyBytes == nil || sd.privateKeyBytes == nil || sd.sign == nil || sd.verify == nil {
		return Suite{}, pqc.ErrInvalidInput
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
	return Suite{prof: prof, sig: sd}, nil
}

func (s Suite) valid() bool {
	return s.prof.Spec.ID != 0 && len(s.prof.Stages) > 0 && s.sig.id != 0
}

// ID returns the 16-bit SuiteID of s.
func (s Suite) ID() pqc.SuiteID { return s.prof.Spec.ID }

// Name returns the canonical suite name, or "authbox-invalid" for zero/invalid suites.
func (s Suite) Name() string {
	if !s.valid() {
		return "authbox-invalid"
	}
	return s.prof.Spec.Name
}

// Spec returns the immutable SuiteSpec metadata for s.
func (s Suite) Spec() pqc.SuiteSpec { return s.prof.Spec }

// SealOverhead returns the exact byte overhead added by single-shot Seal, or 0 for invalid suites.
func (s Suite) SealOverhead() int {
	if !s.valid() {
		return 0
	}
	return wire.FixedHeaderSize + s.prof.Spec.EncOrSaltSize + s.prof.Spec.TagSize + s.prof.Spec.SigSize
}

// VerifyKey is an immutable sender signature verification key (KeyKindAuthVK = 0x03).
type VerifyKey struct {
	suite    Suite
	raw      crypto.PublicKey
	rawBytes []byte
}

func newVerifyKey(s Suite, raw crypto.PublicKey) (*VerifyKey, error) {
	if raw == nil {
		return nil, pqc.ErrInvalidKey
	}
	b, err := s.sig.publicKeyBytes(raw)
	if err != nil || len(b) != s.prof.Spec.SigPKSize {
		return nil, pqc.ErrInvalidKey
	}
	cp := append([]byte(nil), b...)
	return &VerifyKey{
		suite:    s,
		raw:      raw,
		rawBytes: cp,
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
	return vk.suite.prof.Spec.ID
}

// MarshalBinary encodes vk in GPQK tagged binary format (KeyKindAuthVK = 0x03).
func (vk *VerifyKey) MarshalBinary() ([]byte, error) {
	return vk.AppendBinary(nil)
}

// AppendBinary appends the GPQK tagged binary encoding of vk to dst.
func (vk *VerifyKey) AppendBinary(dst []byte) ([]byte, error) {
	if vk == nil || !vk.suite.valid() || vk.raw == nil {
		return nil, pqc.ErrInvalidKey
	}
	return appendGPQK(dst, pqc.KeyKindAuthVK, vk.suite.prof.Spec.ID, vk.rawBytes), nil
}

// Equal reports whether x is a VerifyKey with the same SuiteID and bytes.
func (vk *VerifyKey) Equal(x crypto.PublicKey) bool {
	other, ok := x.(*VerifyKey)
	if !ok || vk == nil || other == nil || !vk.suite.valid() || vk.raw == nil || other.raw == nil || vk.suite.prof.Spec.ID != other.suite.prof.Spec.ID {
		return false
	}
	return subtle.ConstantTimeCompare(vk.rawBytes, other.rawBytes) == 1
}

// UnmarshalVerifyKey parses a GPQK-tagged sender VerifyKey for suite s.
func (s Suite) UnmarshalVerifyKey(encoded []byte) (*VerifyKey, error) {
	if !s.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	rawBytes, err := wire.DecodeKeyHeader(encoded, pqc.KeyKindAuthVK, s.prof.Spec.ID)
	if err != nil {
		return nil, err
	}
	if len(rawBytes) != s.prof.Spec.SigPKSize {
		return nil, pqc.ErrInvalidKey
	}
	raw, err := s.sig.newPublicKey(rawBytes)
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
	raw, err := s.sig.generateKey()
	if err != nil {
		return nil, err
	}
	if raw == nil {
		return nil, pqc.ErrInvalidKey
	}
	vk, err := newVerifyKey(s, raw.Public())
	if err != nil {
		if s.sig.destroyPrivateKey != nil {
			s.sig.destroyPrivateKey(raw)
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
	rawBytes, err := wire.DecodeKeyHeader(encoded, pqc.KeyKindAuthSK, s.prof.Spec.ID)
	if err != nil {
		return nil, err
	}
	if len(rawBytes) != s.prof.Spec.SigSKSize {
		return nil, pqc.ErrInvalidKey
	}
	raw, err := s.sig.newPrivateKey(rawBytes)
	if err != nil {
		return nil, err
	}
	if raw == nil {
		return nil, pqc.ErrInvalidKey
	}
	vk, err := newVerifyKey(s, raw.Public())
	if err != nil {
		if s.sig.destroyPrivateKey != nil {
			s.sig.destroyPrivateKey(raw)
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
	return sk.suite.prof.Spec.ID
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
	return sk.AppendBinary(nil)
}

// AppendBinary appends the GPQK tagged binary encoding of sk to dst.
func (sk *SigningKey) AppendBinary(dst []byte) ([]byte, error) {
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
	rawBytes, err := sk.suite.sig.privateKeyBytes(sk.raw)
	if err != nil {
		return nil, err
	}
	defer subtleext.ClearBytes(rawBytes)
	return appendGPQK(dst, pqc.KeyKindAuthSK, sk.suite.prof.Spec.ID, rawBytes), nil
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
	if sk.raw != nil && sk.suite.sig.destroyPrivateKey != nil {
		sk.suite.sig.destroyPrivateKey(sk.raw) // zeroize:callback-destroy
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
	if sk.suite.prof.Spec.ID != other.suite.prof.Spec.ID {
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
	return sk.suite.sig.sign(sk.raw, digest, &pqc.SignOptions{Context: ctxStr})
}

// RecipientPublicKey is an immutable recipient KEM public key (KeyKindAuthRecipPK = 0x06),
// cryptographically domain-separated from sealbox keys.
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

// MarshalBinary encodes pk in GPQK tagged binary format (KeyKindAuthRecipPK = 0x06).
func (pk *RecipientPublicKey) MarshalBinary() ([]byte, error) {
	return pk.AppendBinary(nil)
}

// AppendBinary appends the GPQK tagged binary encoding of pk to dst.
func (pk *RecipientPublicKey) AppendBinary(dst []byte) ([]byte, error) {
	if pk == nil || !pk.suite.valid() || pk.raw == nil {
		return nil, pqc.ErrInvalidKey
	}
	return appendGPQK(dst, pqc.KeyKindAuthRecipPK, pk.suite.prof.Spec.ID, pk.raw.Raw), nil
}

// Equal reports whether x is a RecipientPublicKey with the same SuiteID and bytes.
func (pk *RecipientPublicKey) Equal(x crypto.PublicKey) bool {
	other, ok := x.(*RecipientPublicKey)
	if !ok || pk == nil || other == nil || pk.raw == nil || other.raw == nil {
		return false
	}
	return pk.suite.prof.Spec.ID == other.suite.prof.Spec.ID && pk.raw.Equal(other.raw)
}

// UnmarshalRecipientPublicKey parses a GPQK-tagged RecipientPublicKey for suite s.
func (s Suite) UnmarshalRecipientPublicKey(encoded []byte) (*RecipientPublicKey, error) {
	if !s.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	rawBytes, err := wire.DecodeKeyHeader(encoded, pqc.KeyKindAuthRecipPK, s.prof.Spec.ID)
	if err != nil {
		return nil, err
	}
	raw, err := cascade.ParsePublicKey(s.prof, rawBytes)
	if err != nil {
		return nil, err
	}
	return &RecipientPublicKey{suite: s, raw: raw}, nil
}

// RecipientPrivateKey is a recipient KEM private key (KeyKindAuthRecipSK = 0x07).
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

// UnmarshalRecipientPrivateKey parses a 40-byte GPQK-tagged RecipientPrivateKey for suite s.
func (s Suite) UnmarshalRecipientPrivateKey(encoded []byte) (*RecipientPrivateKey, error) {
	if !s.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	rawBytes, err := wire.DecodeKeyHeader(encoded, pqc.KeyKindAuthRecipSK, s.prof.Spec.ID)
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

// MarshalBinary encodes sk in 40-byte GPQK master-seed format (KeyKindAuthRecipSK = 0x07).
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
	return appendGPQK(dst, pqc.KeyKindAuthRecipSK, sk.suite.prof.Spec.ID, seed[:]), nil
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
	if sk.suite.prof.Spec.ID != other.suite.prof.Spec.ID {
		return false
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	other.mu.RLock()
	defer other.mu.RUnlock()
	if sk.destroyed || other.destroyed || sk.raw == nil || other.raw == nil {
		return false
	}
	return sk.raw.Equal(other.raw)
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

func appendGPQK(dst []byte, kind pqc.KeyKind, suiteID pqc.SuiteID, raw []byte) []byte {
	hdr := wire.EncodeKeyHeader(wire.KeyHeader{
		Version: pqc.WireVersion,
		KeyKind: kind,
		SuiteID: suiteID,
	})
	dst = append(dst, hdr[:]...)
	return append(dst, raw...)
}
