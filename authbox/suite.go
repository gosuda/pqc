package authbox

import (
	"crypto"
	"crypto/rand"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/cascade"
	"gosuda.org/pqc/internal/wire"
	"gosuda.org/pqc/kem/mlkem"
	"gosuda.org/pqc/sign/hybrid/mldsaed448"
	"gosuda.org/pqc/sign/mldsa"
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
// CMT-4 AEAD DEM, and post-quantum or hybrid signature scheme.
type Suite struct {
	prof cascade.Profile
	sig  signerDesc
}

type pubKeyBytes interface {
	Bytes() []byte
}

type seedKeyGetter interface {
	Seed() ([]byte, error)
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
	return nil, pqc.ErrInvalidKey
}

func destroySigKey(sk crypto.Signer) {
	if k, ok := sk.(destroyer); ok {
		k.Destroy()
	}
}

func signRand(sk crypto.Signer, msg []byte, opts *pqc.SignOptions) ([]byte, error) {
	if sk == nil {
		return nil, pqc.ErrInvalidKey
	}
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

func mldsa87Signer() signerDesc {
	params := mldsa.MLDSA87()
	return signerDesc{
		id:                pqc.SigIDMLDSA87,
		name:              "ML-DSA-87",
		publicKeySize:     mldsa.MLDSA87PublicKeySize,
		privateKeySize:    mldsa.SeedSize,
		signatureSize:     mldsa.MLDSA87SignatureSize,
		generateKey:       func() (crypto.Signer, error) { return mldsa.GenerateKey(params) },
		newPublicKey:      func(b []byte) (crypto.PublicKey, error) { return mldsa.NewPublicKey(params, b) },
		newPrivateKey:     func(b []byte) (crypto.Signer, error) { return mldsa.NewPrivateKey(params, b) },
		publicKeyBytes:    extractSigPKBytes,
		privateKeyBytes:   extractSigSKBytes,
		destroyPrivateKey: destroySigKey,
		sign:              signRand,
		verify: func(pk crypto.PublicKey, msg, sig []byte, opts *pqc.SignOptions) error {
			k, ok := pk.(*mldsa.PublicKey)
			if !ok {
				return pqc.ErrInvalidKey
			}
			return mldsa.Verify(k, msg, sig, opts)
		},
	}
}

func signerForAlgID(sig pqc.SigAlgID) (signerDesc, error) {
	switch sig {
	case pqc.SigIDMLDSA87Ed448:
		return mldsa87Ed448Signer(), nil
	case pqc.SigIDMLDSA87:
		return mldsa87Signer(), nil
	default:
		return signerDesc{}, pqc.ErrUnsupportedSuite
	}
}

func builtInSuite(id pqc.SuiteID) Suite {
	spec, _ := pqc.LookupSuiteSpec(id)
	sd, _ := signerForAlgID(spec.SigAlgID)
	return Suite{
		prof: cascade.Profile{
			Spec:      spec,
			Classical: spec.ClassicalKEM,
			AEAD:      spec.AEAD,
			Stages:    []pqc.KEM{mlkem.MLKEM1024()},
		},
		sig: sd,
	}
}

// Default returns the default authbox suite 0x41 (ML-DSA-87+Ed448 + X448 -> ML-KEM-1024 -> AEGIS-256-CMT).
func Default() Suite {
	return builtInSuite(pqc.SuiteAuthBoxMLDSA87Ed448X448MLKEM1024)
}

// NIST returns the NIST-aligned authbox suite 0x42 (ML-DSA-87 + P-521 -> ML-KEM-1024 -> XAES-256-GCM-CTX).
func NIST() Suite {
	return builtInSuite(pqc.SuiteAuthBoxMLDSA87P521MLKEM1024)
}

// SuiteByID looks up a baseline serial cascaded authbox suite (0x41 or 0x42) by SuiteID.
func SuiteByID(id pqc.SuiteID) (Suite, error) {
	switch id {
	case pqc.SuiteAuthBoxMLDSA87Ed448X448MLKEM1024:
		return Default(), nil
	case pqc.SuiteAuthBoxMLDSA87P521MLKEM1024:
		return NIST(), nil
	default:
		return Suite{}, pqc.ErrUnsupportedSuite
	}
}

// NewCascadedSuite constructs a validated serial cascaded authbox Suite with an
// ML-DSA-based signer, without global registration.
func NewCascadedSuite(id pqc.SuiteID, stages ...pqc.KEM) (Suite, error) {
	spec, ok := pqc.LookupSuiteSpec(id)
	if !ok || spec.Family != pqc.FamilyAuthBox {
		return Suite{}, pqc.ErrUnsupportedSuite
	}
	sd, err := signerForAlgID(spec.SigAlgID)
	if err != nil {
		return Suite{}, err
	}
	return newCascadedSuiteWithSigner(cascadedSuiteArgs{
		spec:   spec,
		sd:     sd,
		stages: stages,
	})
}

type cascadedSuiteArgs struct {
	spec   pqc.SuiteSpec
	sd     signerDesc
	stages []pqc.KEM
}

func validateSignerDesc(sd signerDesc, regSpec pqc.SuiteSpec) error {
	if sd.id != regSpec.SigAlgID || sd.publicKeySize != regSpec.SigPKSize ||
		sd.privateKeySize != regSpec.SigSKSize || sd.signatureSize != regSpec.SigSize {
		return pqc.ErrSuiteMismatch
	}
	if !sd.hasCallbacks() {
		return pqc.ErrInvalidInput
	}
	return nil
}

func (sd signerDesc) hasCallbacks() bool {
	return sd.generateKey != nil && sd.newPublicKey != nil && sd.newPrivateKey != nil &&
		sd.publicKeyBytes != nil && sd.privateKeyBytes != nil && sd.sign != nil && sd.verify != nil
}

func newCascadedSuiteWithSigner(args cascadedSuiteArgs) (Suite, error) {
	regSpec, ok := pqc.LookupSuiteSpec(args.spec.ID)
	if !ok || regSpec.Family != pqc.FamilyAuthBox {
		return Suite{}, pqc.ErrUnsupportedSuite
	}
	if regSpec != args.spec {
		return Suite{}, pqc.ErrSuiteMismatch
	}
	if err := validateSignerDesc(args.sd, regSpec); err != nil {
		return Suite{}, err
	}
	prof := cascade.Profile{
		Spec:      regSpec,
		Classical: regSpec.ClassicalKEM,
		AEAD:      regSpec.AEAD,
		Stages:    append([]pqc.KEM(nil), args.stages...),
	}
	if err := cascade.ValidateProfile(prof); err != nil {
		return Suite{}, err
	}
	if !wire.MatchesKEMStages(regSpec, args.stages) {
		return Suite{}, pqc.ErrSuiteMismatch
	}
	return Suite{prof: prof, sig: args.sd}, nil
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

// Security returns the security metadata for s, or a zero value for invalid suites.
func (s Suite) Security() pqc.Security {
	if !s.valid() {
		return pqc.Security{}
	}
	return s.prof.Spec.Security
}

// SealOverhead returns the exact byte overhead added by single-shot SealTo, or 0 for invalid suites.
func (s Suite) SealOverhead() int {
	if !s.valid() {
		return 0
	}
	return wire.StartHeaderSize + s.prof.Spec.EncOrSaltSize + s.prof.Spec.TagSize + s.prof.Spec.SigSize
}

// GenerateSigningKey generates a fresh sender signing keypair for the Default() suite (0x41).
func GenerateSigningKey() (*SigningKey, error) {
	return Default().GenerateSigningKey()
}

// GenerateRecipientKey generates a fresh recipient KEM keypair for the Default() suite (0x41).
func GenerateRecipientKey() (*RecipientPrivateKey, error) {
	return Default().GenerateRecipientKey()
}
