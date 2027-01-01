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

const (
	dhkemP256   = 0x0010
	dhkemP384   = 0x0011
	dhkemP521   = 0x0012
	dhkemX25519 = 0x0020
)

// NewKEM returns a built-in HPKE KEM by its ID.
func NewKEM(id uint16) (KEM, error) {
	if id < privateKEMMinID && validHPKEKEMIDCore(id) {
		return newPQKEM(id)
	}
	switch id {
	case dhkemP256:
		return kem{id: dhkemP256}, nil
	case dhkemP384:
		return kem{id: dhkemP384}, nil
	case dhkemP521:
		return kem{id: dhkemP521}, nil
	case dhkemX25519:
		return kem{id: dhkemX25519}, nil
	default:
		return nil, pqc.ErrUnsupportedSuite
	}
}

// DHKEM returns the RFC 9180 KEM for P-256, P-384, P-521, or X25519.
// For an unsupported curve it returns a KEM with ID zero whose operations fail.
// Only ModeBase is supported for these standard-library KEMs.
func DHKEM(curve ecdh.Curve) KEM {
	switch curve {
	case ecdh.P256():
		return kem{id: dhkemP256}
	case ecdh.P384():
		return kem{id: dhkemP384}
	case ecdh.P521():
		return kem{id: dhkemP521}
	case ecdh.X25519():
		return kem{id: dhkemX25519}
	default:
		return kem{}
	}
}

type dhkemInfo struct {
	curve                         ecdh.Curve
	name                          string
	public, private, secret, bits int
}

func dhkemProfile(id uint16) (dhkemInfo, bool) {
	switch id {
	case dhkemP256:
		return dhkemInfo{ecdh.P256(), "DHKEM(P-256, HKDF-SHA256)", 65, 32, 32, 128}, true
	case dhkemP384:
		return dhkemInfo{ecdh.P384(), "DHKEM(P-384, HKDF-SHA384)", 97, 48, 48, 192}, true
	case dhkemP521:
		return dhkemInfo{ecdh.P521(), "DHKEM(P-521, HKDF-SHA512)", 133, 66, 64, 256}, true
	case dhkemX25519:
		return dhkemInfo{ecdh.X25519(), "DHKEM(X25519, HKDF-SHA256)", 32, 32, 32, 128}, true
	default:
		return dhkemInfo{}, false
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
			priv = copyingDecapsulator{priv, export}
		}
	}
	key, err := stdhpke.NewMLKEMPrivateKey(priv)
	return standardPrivate(key, err, exportable)
}

type copyingDecapsulator struct {
	crypto.Decapsulator
	export interface{ Bytes() []byte }
}

func (d copyingDecapsulator) Bytes() []byte { return bytes.Clone(d.export.Bytes()) }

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
		return nil, hpkePolicyError{}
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

func fromStandardKEM(std stdhpke.KEM) (kem, error) {
	if policy.IsNil(std) {
		return kem{}, pqc.ErrInvalidKey
	}
	k, err := NewKEM(std.ID())
	if err != nil {
		return kem{}, err
	}
	return k.hpkeKEM(), nil
}

func wrapStandardPublic(k kem, pk stdhpke.PublicKey, err error) (PublicKey, error) {
	if err != nil || pk == nil {
		return nil, pqc.ErrInvalidKey
	}
	return &publicKey{kem: k, std: pk}, nil
}

func wrapStandardPrivate(k kem, sk stdhpke.PrivateKey, err error, exportable bool) (PrivateKey, error) {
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
