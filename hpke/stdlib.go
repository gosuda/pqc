package hpke

import (
	"bytes"
	"crypto"
	"crypto/ecdh"
	"crypto/fips140"
	stdhpke "crypto/hpke"
	stdmlkem "crypto/mlkem"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/policy"
	"gosuda.org/pqc/internal/subtleext"
)

var (
	kemP256        = dhkem(ecdh.P256(), 0x0010, "DHKEM(P-256, HKDF-SHA256)", dhkemSizes{65, 32, 32, 128})
	kemP384        = dhkem(ecdh.P384(), 0x0011, "DHKEM(P-384, HKDF-SHA384)", dhkemSizes{97, 48, 48, 192})
	kemP521        = dhkem(ecdh.P521(), 0x0012, "DHKEM(P-521, HKDF-SHA512)", dhkemSizes{133, 66, 64, 256})
	kemX25519      = dhkem(ecdh.X25519(), 0x0020, "DHKEM(X25519, HKDF-SHA256)", dhkemSizes{32, 32, 32, 128})
	unsupportedKEM = &kem{}

	builtInKEMs = map[uint16]*kem{
		kemP256.ID(): kemP256, kemP384.ID(): kemP384, kemP521.ID(): kemP521, kemX25519.ID(): kemX25519,
		pqc.KEMIDMLKEM512: kem512, pqc.KEMIDMLKEM768: kem768, pqc.KEMIDMLKEM1024: kem1024,
		pqc.KEMIDMLKEM768P256: kem768P256, pqc.KEMIDMLKEM1024P384: kem1024P384, pqc.KEMIDXWing: kemXWing,
	}
)

// NewKEM returns a built-in HPKE KEM by its ID.
func NewKEM(id uint16) (KEM, error) {
	if k := builtInKEMs[id]; k != nil {
		return k, nil
	}
	return nil, pqc.ErrUnsupportedSuite
}

// DHKEM returns the RFC 9180 KEM for P-256, P-384, P-521, or X25519.
// For an unsupported curve it returns a KEM with ID zero whose operations fail.
// Only ModeBase is supported for these standard-library KEMs.
func DHKEM(curve ecdh.Curve) KEM {
	switch curve {
	case ecdh.P256():
		return kemP256
	case ecdh.P384():
		return kemP384
	case ecdh.P521():
		return kemP521
	case ecdh.X25519():
		return kemX25519
	default:
		return unsupportedKEM
	}
}

type dhkemSizes struct{ public, private, secret, classicalBits int }

func dhkem(curve ecdh.Curve, id uint16, name string, sizes dhkemSizes) *kem {
	sec := pqc.Security{
		ClassicalBits: sizes.classicalBits, Assumptions: pqc.AssumptionECC,
		Status: pqc.StatusFinal, IND: pqc.INDCCA2, Reject: pqc.RejectExplicit, FIPS: pqc.FIPSDelegated,
	}
	if curve == ecdh.X25519() {
		sec.FIPS = pqc.FIPSNone
	}
	return &kem{
		desc: KEMDesc{
			ID: id, Name: name, Security: sec, PublicKeySize: sizes.public,
			PrivateKeySize: sizes.private, EncSize: sizes.public, SharedSecretSize: sizes.secret,
		},
		std: stdhpke.DHKEM(curve),
		support: func(pqc.Operation) pqc.OperationSupport {
			if curve == ecdh.X25519() && fips140.Enforced() {
				return policy.Deny(pqc.ErrPolicyViolation)
			}
			return policy.Allow(pqc.BackendStandard)
		},
	}
}

// NewDHKEMPublicKey wraps an existing ECDH public key.
func NewDHKEMPublicKey(pub *ecdh.PublicKey) (PublicKey, error) {
	if pub == nil {
		return nil, pqc.ErrInvalidKey
	}
	return standardPublic(stdhpke.NewDHKEMPublicKey(pub))
}

// NewDHKEMPrivateKey borrows an existing ECDH key exchanger. An opaque key
// can receive messages without making its private bytes available.
func NewDHKEMPrivateKey(priv ecdh.KeyExchanger) (PrivateKey, error) {
	if policy.IsNil(priv) {
		return nil, pqc.ErrInvalidKey
	}
	_, exportable := priv.(*ecdh.PrivateKey)
	key, err := stdhpke.NewDHKEMPrivateKey(priv)
	return standardPrivate(key, err, exportable)
}

// NewMLKEMPublicKey wraps a standard ML-KEM-768 or ML-KEM-1024 encapsulator.
func NewMLKEMPublicKey(pub crypto.Encapsulator) (PublicKey, error) {
	if policy.IsNil(pub) {
		return nil, pqc.ErrInvalidKey
	}
	return standardPublic(stdhpke.NewMLKEMPublicKey(pub))
}

// NewMLKEMPrivateKey borrows a decapsulator with a standard ML-KEM-768 or
// ML-KEM-1024 public key. Bytes requires the decapsulator to export a seed.
func NewMLKEMPrivateKey(priv crypto.Decapsulator) (PrivateKey, error) {
	if policy.IsNil(priv) {
		return nil, pqc.ErrInvalidKey
	}
	export, exportable := priv.(interface{ Bytes() []byte })
	if exportable {
		switch priv.(type) {
		case *stdmlkem.DecapsulationKey768, *stdmlkem.DecapsulationKey1024:
			// Standard decapsulators already return an owned copy.
		default:
			priv = copyingDecapsulator{priv, func() []byte { return export.Bytes() }}
		}
	}
	key, err := stdhpke.NewMLKEMPrivateKey(priv)
	return standardPrivate(key, err, exportable)
}

type copyingDecapsulator struct {
	crypto.Decapsulator
	export func() []byte
}

func (d copyingDecapsulator) Bytes() []byte { return bytes.Clone(d.export()) }

// NewHybridPublicKey wraps compatible standard ML-KEM and ECDH public keys.
func NewHybridPublicKey(pq crypto.Encapsulator, classical *ecdh.PublicKey) (PublicKey, error) {
	if policy.IsNil(pq) || classical == nil {
		return nil, pqc.ErrInvalidKey
	}
	return standardPublic(stdhpke.NewHybridPublicKey(pq, classical))
}

// NewHybridPrivateKey borrows compatible ML-KEM and ECDH private keys.
// Bytes fails because the combination has no HPKE seed encoding.
func NewHybridPrivateKey(pq crypto.Decapsulator, classical ecdh.KeyExchanger) (PrivateKey, error) {
	if policy.IsNil(pq) || policy.IsNil(classical) {
		return nil, pqc.ErrInvalidKey
	}
	if fips140.Enforced() && classical.Curve() == ecdh.X25519() {
		return nil, errHPKEPolicy
	}
	key, err := stdhpke.NewHybridPrivateKey(pq, classical)
	return standardPrivate(key, err, false)
}

func standardPublic(pk stdhpke.PublicKey, err error) (PublicKey, error) {
	if err != nil || pk == nil {
		return nil, pqc.ErrInvalidKey
	}
	k, err := fromStandardKEM(pk.KEM())
	if err != nil {
		return nil, err
	}
	if err := k.require(pqc.OpImportPublicKey); err != nil {
		return nil, err
	}
	return &publicKey{kem: k, std: pk}, nil
}

func standardPrivate(sk stdhpke.PrivateKey, err error, exportable bool) (PrivateKey, error) {
	if err != nil || sk == nil {
		return nil, pqc.ErrInvalidKey
	}
	k, err := fromStandardKEM(sk.KEM())
	if err != nil {
		return nil, err
	}
	if err := k.require(pqc.OpParseKey); err != nil {
		return nil, err
	}
	return wrapStandardPrivate(k, sk, nil, exportable)
}

func fromStandardKEM(std stdhpke.KEM) (*kem, error) {
	if policy.IsNil(std) {
		return nil, pqc.ErrInvalidKey
	}
	if k := builtInKEMs[std.ID()]; k != nil {
		return k, nil
	}
	return nil, pqc.ErrUnsupportedSuite
}

func wrapStandardPublic(k *kem, pk stdhpke.PublicKey, err error) (PublicKey, error) {
	if err != nil || pk == nil {
		return nil, pqc.ErrInvalidKey
	}
	return &publicKey{kem: k, std: pk}, nil
}

func wrapStandardPrivate(k *kem, sk stdhpke.PrivateKey, err error, exportable bool) (PrivateKey, error) {
	if err != nil || sk == nil {
		return nil, pqc.ErrInvalidKey
	}
	pub := &publicKey{kem: k, std: sk.PublicKey()}
	return &privateKey{kem: k, pub: pub, std: sk, stdExportable: exportable}, nil
}

// FromStdlibPublicKey imports a standard library HPKE public key by its raw encoding.
func FromStdlibPublicKey(pk stdhpke.PublicKey) (PublicKey, error) {
	if policy.IsNil(pk) {
		return nil, pqc.ErrInvalidKey
	}
	k, err := fromStandardKEM(pk.KEM())
	if err != nil {
		return nil, err
	}
	return k.NewPublicKey(pk.Bytes())
}

// FromStdlibPrivateKey imports a standard library HPKE private key by its
// private encoding. Opaque keys must be used through a borrowing constructor.
func FromStdlibPrivateKey(sk stdhpke.PrivateKey) (PrivateKey, error) {
	if policy.IsNil(sk) {
		return nil, pqc.ErrInvalidKey
	}
	k, err := fromStandardKEM(sk.KEM())
	if err != nil {
		return nil, err
	}
	if s := k.Support(pqc.OpParseKey); !s.Allowed {
		return nil, s.Reason
	}
	raw, err := sk.Bytes()
	if err != nil {
		return nil, pqc.ErrKeyNotExportable
	}
	// Go's hybrid private-key encoding can alias the standard key's seed.
	// A custom ML-KEM decapsulator can likewise supply its own Bytes result.
	return k.NewPrivateKey(raw)
}

func (pk *publicKey) ToStdlibHPKEKey() (stdhpke.PublicKey, error) {
	if err := pk.check(); err != nil {
		return nil, err
	}
	if pk.std != nil {
		return pk.std, nil
	}
	std := stdlibKEM(pk.kem.ID())
	if std == nil {
		return nil, pqc.ErrUnsupportedSuite
	}
	return std.NewPublicKey(pk.Bytes())
}

func (sk *privateKey) ToStdlibHPKEKey() (stdhpke.PrivateKey, error) {
	if sk == nil {
		return nil, pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	return sk.stdlibKeyLocked()
}

// +checklocksread:sk.mu
func (sk *privateKey) stdlibKeyLocked() (stdhpke.PrivateKey, error) {
	if err := sk.checkAliveLocked(); err != nil {
		return nil, err
	}
	if sk.std != nil {
		return sk.std, nil
	}
	std := stdlibKEM(sk.kem.ID())
	if std == nil {
		return nil, pqc.ErrUnsupportedSuite
	}
	raw, err := sk.dec.exportBytes()
	if err != nil {
		return nil, err
	}
	defer subtleext.ClearBytes(raw)
	return std.NewPrivateKey(raw)
}
