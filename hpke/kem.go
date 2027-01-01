package hpke

import (
	"crypto"
	"crypto/fips140"
	stdhpke "crypto/hpke"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/policy"
	"gosuda.org/pqc/internal/secretmem"
	"gosuda.org/pqc/internal/subtleext"
)

// KEM is a Key Encapsulation Mechanism identified by its HPKE code point.
type KEM interface {
	ID() uint16
	GenerateKey() (PrivateKey, error)
	kemKeyImport
	kemMetadata
	kemSizes
}

type kemKeyImport interface {
	NewPublicKey([]byte) (PublicKey, error)
	NewPrivateKey([]byte) (PrivateKey, error)
	DeriveKeyPair(ikm []byte) (PrivateKey, error)
	kemImplementation()
}

type kemMetadata interface {
	Name() string
	Security() pqc.Security
	Support(pqc.Operation) pqc.OperationSupport
}

type kemSizes interface {
	PublicKeySize() int
	PrivateKeySize() int
	EncSize() int
	SharedSecretSize() int
}

// KEMDesc describes a pluggable KEM for private-use HPKE IDs (0xFF00..0xFFFF).
// Key callbacks may run concurrently and may query HPKE key metadata. An
// in-flight callback must not call Destroy on the same key, since Destroy
// waits for that callback to return. DestroyPrivateKey runs after all active
// callbacks finish and must not recursively destroy the HPKE key either.
type KEMDesc struct {
	ID               uint16
	Name             string
	Security         pqc.Security
	PublicKeySize    int
	PrivateKeySize   int
	EncSize          int
	SharedSecretSize int
	GenerateKey      func() (crypto.Decapsulator, error)
	NewPublicKey     func([]byte) (crypto.Encapsulator, error)
	NewPrivateKey    func([]byte) (crypto.Decapsulator, error)
	// PrivateKeyBytes returns a fresh caller-owned private encoding, when available.
	PrivateKeyBytes   func(crypto.Decapsulator) ([]byte, error)
	DestroyPrivateKey func(crypto.Decapsulator)
}

type kem struct {
	desc          KEMDesc
	std           stdhpke.KEM
	generate      func() (*privateMaterial, error)
	importPrivate func([]byte) (*privateMaterial, error)
	importPublic  func([]byte) (encapsulationKey, error)
	support       func(pqc.Operation) pqc.OperationSupport
}

// NewPrivateKEM constructs a private-use KEM without registering it globally.
func NewPrivateKEM(desc KEMDesc) (KEM, error) {
	idOK, descOK := validateHPKEKEMDescCore(hpkeKEMDescCheck{
		ID: desc.ID, NameLen: len(desc.Name), PublicKeySize: desc.PublicKeySize, PrivateKeySize: desc.PrivateKeySize,
		EncSize: desc.EncSize, SharedSecretSize: desc.SharedSecretSize, HasPrivateKeyBytes: desc.PrivateKeyBytes != nil,
		HasCallbacks: desc.GenerateKey != nil && desc.NewPublicKey != nil && desc.NewPrivateKey != nil,
	})
	if !idOK {
		return nil, pqc.ErrUnsupportedSuite
	}
	if !descOK {
		return nil, pqc.ErrInvalidInput
	}
	return &kem{
		desc: desc,
		generate: func() (*privateMaterial, error) {
			sk, err := desc.GenerateKey()
			return customPrivate(desc, sk, err)
		},
		importPrivate: func(b []byte) (*privateMaterial, error) {
			sk, err := desc.NewPrivateKey(b)
			return customPrivate(desc, sk, err)
		},
		importPublic: func(b []byte) (encapsulationKey, error) {
			pk, err := desc.NewPublicKey(b)
			if err != nil || policy.IsNil(pk) {
				return nil, invalidKeyUnless(err)
			}
			return standardEncapsulator{pk}, nil
		},
		support: func(pqc.Operation) pqc.OperationSupport { return policy.Allow(pqc.BackendExternal) },
	}, nil
}

func (*kem) kemImplementation() {}
func (k *kem) valid() bool {
	return k != nil && (k.std != nil || (k.generate != nil && validHPKEKEMIDCore(k.ID())))
}

func (k *kem) ID() uint16 {
	if k == nil {
		return 0
	}
	return k.desc.ID
}

func (k *kem) Name() string {
	if !k.valid() {
		return "hpke-invalid"
	}
	return k.desc.Name
}

func (k *kem) Security() pqc.Security {
	if !k.valid() {
		return pqc.Security{}
	}
	return k.desc.Security
}

func (k *kem) PublicKeySize() int {
	if k == nil {
		return 0
	}
	return k.desc.PublicKeySize
}

func (k *kem) PrivateKeySize() int {
	if k == nil {
		return 0
	}
	return k.desc.PrivateKeySize
}

func (k *kem) EncSize() int {
	if k == nil {
		return 0
	}
	return k.desc.EncSize
}

func (k *kem) SharedSecretSize() int {
	if k == nil {
		return 0
	}
	return k.desc.SharedSecretSize
}

func (k *kem) Support(op pqc.Operation) pqc.OperationSupport {
	if !k.valid() {
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
	switch op {
	case pqc.OpGenerateKey, pqc.OpImportPublicKey, pqc.OpImportRaw, pqc.OpParseKey:
		return k.operationSupport(op)
	default:
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
}

func (k *kem) operationSupport(op pqc.Operation) pqc.OperationSupport {
	if k != nil {
		if check := k.support; check != nil {
			return check(op)
		}
	}
	return policy.Deny(pqc.ErrUnsupportedSuite)
}

func (k *kem) require(op pqc.Operation) error {
	if k == nil {
		return pqc.ErrUnsupportedSuite
	}
	if s := k.Support(op); !s.Allowed {
		return s.Reason
	}
	return nil
}

func (k *kem) GenerateKey() (PrivateKey, error) {
	if err := k.require(pqc.OpGenerateKey); err != nil {
		return nil, err
	}
	if k.std != nil {
		sk, err := k.std.GenerateKey()
		return wrapStandardPrivate(k, sk, err, true)
	}
	mat, err := k.generate()
	return k.wrapPrivate(mat, err)
}

func (k *kem) NewPrivateKey(b []byte) (PrivateKey, error) {
	if err := k.require(pqc.OpParseKey); err != nil {
		return nil, err
	}
	if k.PrivateKeySize() != 0 && len(b) != k.PrivateKeySize() {
		return nil, pqc.ErrInvalidKey
	}
	if k.std != nil {
		sk, err := k.std.NewPrivateKey(b)
		return wrapStandardPrivate(k, sk, err, true)
	}
	mat, err := k.importPrivate(b)
	return k.wrapPrivate(mat, err)
}

func (k *kem) NewPublicKey(b []byte) (PublicKey, error) {
	if err := k.require(pqc.OpImportPublicKey); err != nil {
		return nil, err
	}
	if len(b) != k.PublicKeySize() {
		return nil, pqc.ErrInvalidKey
	}
	if k.std != nil {
		pk, err := k.std.NewPublicKey(b)
		return wrapStandardPublic(k, pk, err)
	}
	enc, err := k.importPublic(b)
	if err != nil {
		return nil, err
	}
	return &publicKey{kem: k, enc: enc}, nil
}

func (k *kem) DeriveKeyPair(ikm []byte) (PrivateKey, error) {
	if err := k.require(pqc.OpParseKey); err != nil {
		return nil, err
	}
	if k.std != nil {
		sk, err := k.std.DeriveKeyPair(ikm)
		return wrapStandardPrivate(k, sk, err, true)
	}
	if (k.ID() == pqc.KEMIDMLKEM512 || k.ID() >= privateKEMMinID) && len(ikm) < k.PrivateKeySize() {
		return nil, pqc.ErrInvalidInput
	}
	return k.derivePQKey(ikm)
}

func (k *kem) derivePQKey(ikm []byte) (PrivateKey, error) {
	if k.PrivateKeySize() <= 0 {
		return nil, pqc.ErrInvalidInput
	}
	l16, err := toUint16Len(k.PrivateKeySize())
	if err != nil {
		return nil, err
	}
	var suiteID [hpkeCoreKEMSuiteIDLen]byte
	encodeHPKEKEMSuiteIDCore(&suiteID, k.ID())
	op := kdfOp{ver: stdVersionLabel, sid: suiteID[:], ikm: ikm, label: "DeriveKeyPair", length: l16}
	var dk []byte
	if fips140.Enabled() {
		dk, err = (kdfAlgorithm{id: pqc.KDFIDSHAKE256}).labeledDerive(op)
	} else {
		secretmem.Do(func() { dk, err = (kdfAlgorithm{id: pqc.KDFIDSHAKE256}).labeledDerive(op) })
	}
	if err != nil {
		return nil, err
	}
	defer subtleext.ClearBytes(dk)
	return k.NewPrivateKey(dk)
}

func (k *kem) wrapPrivate(mat *privateMaterial, err error) (PrivateKey, error) {
	if err != nil || mat == nil {
		return nil, invalidKeyUnless(err)
	}
	var external *callbackLifetime
	if k.ID() >= privateKEMMinID {
		external = new(callbackLifetime)
	}
	return &privateKey{kem: k, dec: mat, pub: &publicKey{kem: k, enc: mat.public}, external: external}, nil
}

func invalidKeyUnless(err error) error {
	if err != nil {
		return err
	}
	return pqc.ErrInvalidKey
}
