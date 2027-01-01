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
	hpkeKEM() kem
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

// A built-in handle contains only its code point. A private handle additionally
// holds the descriptor copied at construction; keys share that immutable copy.
type kem struct {
	id      uint16
	private *KEMDesc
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
	return kem{id: desc.ID, private: &desc}, nil
}

func (k kem) hpkeKEM() kem { return k }
func (k kem) ID() uint16   { return k.id }

func (k kem) Name() string {
	if d := k.private; d != nil {
		return d.Name
	}
	if info, ok := dhkemProfile(k.id); ok {
		return info.name
	}
	return k.nativeName()
}

func (k kem) Security() pqc.Security {
	if d := k.private; d != nil {
		return d.Security
	}
	if info, ok := dhkemProfile(k.id); ok {
		fips := pqc.FIPSDelegated
		if k.id == dhkemX25519 {
			fips = pqc.FIPSNone
		}
		return pqc.Security{
			ClassicalBits: info.bits, Assumptions: pqc.AssumptionECC,
			Status: pqc.StatusFinal, IND: pqc.INDCCA2, Reject: pqc.RejectExplicit, FIPS: fips,
		}
	}
	return k.nativeSecurity()
}

type kemSizesInfo struct{ public, private, enc, secret int }

func (k kem) sizes() kemSizesInfo {
	if d := k.private; d != nil {
		return kemSizesInfo{d.PublicKeySize, d.PrivateKeySize, d.EncSize, d.SharedSecretSize}
	}
	if info, ok := dhkemProfile(k.id); ok {
		return kemSizesInfo{info.public, info.private, info.public, info.secret}
	}
	return k.nativeSizes()
}

func (k kem) PublicKeySize() int    { return k.sizes().public }
func (k kem) PrivateKeySize() int   { return k.sizes().private }
func (k kem) EncSize() int          { return k.sizes().enc }
func (k kem) SharedSecretSize() int { return k.sizes().secret }

func (k kem) Support(op pqc.Operation) pqc.OperationSupport {
	switch op {
	case pqc.OpGenerateKey, pqc.OpImportPublicKey, pqc.OpImportRaw, pqc.OpParseKey:
		return k.operationSupport(op)
	default:
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
}

func (k kem) operationSupport(op pqc.Operation) pqc.OperationSupport {
	if k.private != nil {
		return policy.Allow(pqc.BackendExternal)
	}
	if _, ok := dhkemProfile(k.id); ok {
		if k.id == dhkemX25519 && fips140.Enforced() {
			return policy.Deny(pqc.ErrPolicyViolation)
		}
		return policy.Allow(pqc.BackendStandard)
	}
	return k.nativeSupport(op)
}

func (k kem) require(op pqc.Operation) error {
	if s := k.Support(op); !s.Allowed {
		return s.Reason
	}
	return nil
}

func (k kem) GenerateKey() (PrivateKey, error) {
	if err := k.require(pqc.OpGenerateKey); err != nil {
		return nil, err
	}
	if std := k.standardDHKEM(); std != nil {
		sk, err := std.GenerateKey()
		return wrapStandardPrivate(k, sk, err, true)
	}
	mat, err := k.generate()
	return k.wrapPrivate(mat, err)
}

func (k kem) NewPrivateKey(b []byte) (PrivateKey, error) {
	if err := k.require(pqc.OpParseKey); err != nil {
		return nil, err
	}
	if size := k.PrivateKeySize(); size != 0 && len(b) != size {
		return nil, pqc.ErrInvalidKey
	}
	if std := k.standardDHKEM(); std != nil {
		sk, err := std.NewPrivateKey(b)
		return wrapStandardPrivate(k, sk, err, true)
	}
	mat, err := k.importPrivate(b)
	return k.wrapPrivate(mat, err)
}

func (k kem) NewPublicKey(b []byte) (PublicKey, error) {
	if err := k.require(pqc.OpImportPublicKey); err != nil {
		return nil, err
	}
	if len(b) != k.PublicKeySize() {
		return nil, pqc.ErrInvalidKey
	}
	if std := k.standardDHKEM(); std != nil {
		pk, err := std.NewPublicKey(b)
		return wrapStandardPublic(k, pk, err)
	}
	enc, err := k.importPublic(b)
	if err != nil {
		return nil, err
	}
	return &publicKey{kem: k, enc: enc}, nil
}

func (k kem) DeriveKeyPair(ikm []byte) (PrivateKey, error) {
	if err := k.require(pqc.OpParseKey); err != nil {
		return nil, err
	}
	if std := k.standardDHKEM(); std != nil {
		sk, err := std.DeriveKeyPair(ikm)
		return wrapStandardPrivate(k, sk, err, true)
	}
	return k.derivePQKey(ikm)
}

func (k kem) derivePQKey(ikm []byte) (PrivateKey, error) {
	size := k.PrivateKeySize()
	if size <= 0 || ((k.id == pqc.KEMIDMLKEM512 || k.private != nil) && len(ikm) < size) {
		return nil, pqc.ErrInvalidInput
	}
	l16, err := toUint16Len(size)
	if err != nil {
		return nil, err
	}
	var suiteID [hpkeCoreKEMSuiteIDLen]byte
	encodeHPKEKEMSuiteIDCore(&suiteID, k.id)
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

func (k kem) wrapPrivate(mat *privateMaterial, err error) (PrivateKey, error) {
	if err != nil || mat == nil {
		return nil, invalidKeyUnless(err)
	}
	var external *callbackLifetime
	if k.private != nil {
		external = new(callbackLifetime)
	}
	return &privateKey{kem: k, dec: mat, pub: &publicKey{kem: k, enc: mat.public}, external: external}, nil
}

func (k kem) standardDHKEM() stdhpke.KEM {
	if info, ok := dhkemProfile(k.id); ok {
		return stdhpke.DHKEM(info.curve)
	}
	return nil
}

func invalidKeyUnless(err error) error {
	if err != nil {
		return err
	}
	return pqc.ErrInvalidKey
}
