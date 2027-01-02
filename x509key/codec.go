package x509key

import (
	"crypto/subtle"
	"crypto/x509/pkix"
	"encoding/asn1"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/secretmem"
	"gosuda.org/pqc/internal/subtleext"
)

type publicKey interface {
	comparable
	ExportRaw() ([]byte, error)
}

type privateKey[P publicKey] interface {
	comparable
	PublicKey() P
	Destroy()
}

// Codec reads and writes keys for a single algorithm, parameter set, and
// signature mode. The zero value cannot read or write keys.
type Codec[P publicKey, S privateKey[P]] struct {
	format           keyFormat
	err              error
	matchPublic      func(P) error
	importPublic     func([]byte) (P, error)
	importSeed       func([]byte) (S, error)
	importExpanded   func([]byte) (S, error)
	importComponents func([]byte, []byte) (S, error)
	exportSeed       func(S) ([]byte, error)
	exportExpanded   func(S) ([]byte, error)
}

func (c Codec[P, S]) ready() error {
	if c.err != nil {
		return c.err
	}
	if c.importPublic == nil {
		return pqc.ErrUnsupportedSuite
	}
	return nil
}

func (c Codec[P, S]) checkOID(oid asn1.ObjectIdentifier) error {
	if oid.Equal(c.format.OID) {
		return nil
	}
	if _, err := formatFromOID(oid); err != nil {
		return err
	}
	return pqc.ErrSuiteMismatch
}

type spkiASN1 struct {
	Algo      pkix.AlgorithmIdentifier
	PublicKey asn1.BitString
}

type pkcs8ASN1 struct {
	Version    int
	Algo       pkix.AlgorithmIdentifier
	PrivateKey []byte
}

// MarshalSPKI encodes pk as DER SubjectPublicKeyInfo.
func (c Codec[P, S]) MarshalSPKI(pk P) ([]byte, error) {
	if err := c.ready(); err != nil {
		return nil, err
	}
	if err := c.checkPublic(pk); err != nil {
		return nil, err
	}
	raw, err := pk.ExportRaw()
	if err != nil {
		return nil, err
	}
	return asn1.Marshal(spkiASN1{
		Algo:      pkix.AlgorithmIdentifier{Algorithm: c.format.OID},
		PublicKey: asn1.BitString{Bytes: raw, BitLength: len(raw) * 8},
	})
}

func (c Codec[P, S]) checkPublic(pk P) error {
	var zero P
	if pk == zero {
		return pqc.ErrInvalidKey
	}
	if c.matchPublic != nil {
		return c.matchPublic(pk)
	}
	return nil
}

// ParseSPKI parses one canonical DER SubjectPublicKeyInfo. It does not retain der.
func (c Codec[P, S]) ParseSPKI(der []byte) (P, error) {
	var zero P
	if err := c.ready(); err != nil {
		return zero, err
	}
	oid, raw, err := parseSPKIEnvelope(der)
	if err != nil {
		return zero, err
	}
	if err = c.checkOID(oid); err != nil {
		return zero, err
	}
	if len(raw) != c.format.publicSize {
		return zero, pqc.ErrInvalidKey
	}
	return c.importPublic(raw)
}

// MarshalPKCS8 encodes sk as DER PKCS#8 using Canonical material.
// The returned bytes contain private key material. The caller owns and clears them.
func (c Codec[P, S]) MarshalPKCS8(sk S) ([]byte, error) {
	return c.MarshalPKCS8WithOptions(sk, PrivateOptions{})
}

// MarshalPKCS8WithOptions encodes sk as DER PKCS#8 with the requested material.
// The returned bytes contain private key material. The caller owns and clears them.
func (c Codec[P, S]) MarshalPKCS8WithOptions(sk S, opts PrivateOptions) ([]byte, error) {
	if err := c.ready(); err != nil {
		return nil, err
	}
	var zero S
	if sk == zero {
		return nil, pqc.ErrInvalidKey
	}
	if err := c.checkPublic(sk.PublicKey()); err != nil {
		return nil, err
	}
	var out []byte
	var err error
	secretmem.Do(func() {
		var inner []byte
		inner, err = c.marshalPrivateMaterial(sk, opts.Material)
		if err != nil {
			return
		}
		out, err = marshalPrivateEnvelope(c.format.OID, inner)
	})
	return out, err
}

//go:noinline
func marshalPrivateEnvelope(oid asn1.ObjectIdentifier, inner []byte) ([]byte, error) {
	defer subtleext.ClearBytes(inner)
	return asn1.Marshal(pkcs8ASN1{
		Algo:       pkix.AlgorithmIdentifier{Algorithm: oid},
		PrivateKey: inner,
	})
}

// ParsePKCS8 parses one canonical DER OneAsymmetricKey. It checks an embedded
// public key against the imported key and does not retain or clear der.
func (c Codec[P, S]) ParsePKCS8(der []byte) (S, error) {
	var zero S
	if err := c.ready(); err != nil {
		return zero, err
	}
	var sk S
	var err error
	secretmem.Do(func() {
		sk, err = c.parsePKCS8Secret(der)
	})
	return sk, err
}

func (c Codec[P, S]) parsePKCS8Secret(der []byte) (S, error) {
	var zero S
	enc, err := parsePKCS8Envelope(der)
	if err != nil {
		return zero, err
	}
	if err := c.checkOID(enc.oid); err != nil {
		return zero, err
	}
	if !enc.validPublicSize(c.format.publicSize) {
		return zero, pqc.ErrInvalidKey
	}
	material, err := c.format.parsePrivateMaterial(enc.private)
	if err != nil {
		return zero, err
	}
	sk, err := c.importPrivateMaterial(material)
	if err != nil {
		return zero, err
	}
	if enc.public != nil {
		if err := enc.comparePublic(sk.PublicKey().ExportRaw()); err != nil {
			sk.Destroy()
			return zero, err
		}
	}
	return sk, nil
}

func (enc pkcs8Envelope) comparePublic(got []byte, err error) error {
	if err != nil {
		return err
	}
	if subtle.ConstantTimeCompare(got, enc.public) != 1 {
		return pqc.ErrInvalidKey
	}
	return nil
}
