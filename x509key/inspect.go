package x509key

import (
	"bytes"
	"encoding/asn1"

	"gosuda.org/pqc"
	"gosuda.org/pqc/curve/ed448"
	"gosuda.org/pqc/curve/x448"
	"gosuda.org/pqc/kem/mlkem"
	"gosuda.org/pqc/sign/mldsa"
	"gosuda.org/pqc/sign/slhdsa"
)

// All supported encodings, including PKCS#8 Both with an embedded public
// key, fit these bounds. Check before ASN.1 or base64 decoding allocates.
const (
	maxSPKIDER  = 4096
	maxPKCS8DER = 8192
)

// KeyInfo describes a key envelope without importing or validating the key.
// Exactly one of MLKEM, MLDSA and SLHDSA is set for a parameterized algorithm.
// The SLHDSA parameters include the signature mode selected by the OID.
// Material is meaningful only for PKCS#8; Canonical denotes a fixed format.
type KeyInfo struct {
	OID          asn1.ObjectIdentifier
	Algorithm    string
	MLKEM        mlkem.Parameters
	MLDSA        mldsa.Parameters
	SLHDSA       slhdsa.Parameters
	Material     PrivateMaterial
	Version      int  // PKCS#8 version Integer: 0 without, 1 with an embedded public key.
	HasPublicKey bool // Whether a PKCS#8 envelope has an embedded public key.
}

type privateLayout uint8

const (
	layoutChoice privateLayout = iota
	layoutSeedOctetString
	layoutExpandedRaw
	layoutComponentSeeds
)

type keyFormat struct {
	KeyInfo
	publicSize  int
	seedSize    int
	privateSize int // Bytes of expanded material, or of the classical seed for a composite.
	layout      privateLayout
}

// InspectSPKI reports the OID and parameters of a DER SubjectPublicKeyInfo.
// It checks the envelope and key length but does not validate the public key.
func InspectSPKI(der []byte) (KeyInfo, error) {
	oid, raw, err := parseSPKIEnvelope(der)
	if err != nil {
		return KeyInfo{}, err
	}
	format, err := formatFromOID(oid)
	if err != nil {
		return KeyInfo{}, err
	}
	if len(raw) != format.publicSize {
		return KeyInfo{}, pqc.ErrInvalidKey
	}
	return format.KeyInfo, nil
}

// InspectPKCS8 reports the OID, parameters and private material representation
// of a DER OneAsymmetricKey. It does not import secret material or check that
// the encoded key components agree; use the matching codec for those checks.
func InspectPKCS8(der []byte) (KeyInfo, error) {
	enc, err := parsePKCS8Envelope(der)
	if err != nil {
		return KeyInfo{}, err
	}
	format, err := formatFromOID(enc.oid)
	if err != nil {
		return KeyInfo{}, err
	}
	if !enc.validPublicSize(format.publicSize) {
		return KeyInfo{}, pqc.ErrInvalidKey
	}
	material, err := format.parsePrivateMaterial(enc.private)
	if err != nil {
		return KeyInfo{}, err
	}
	info := format.KeyInfo
	info.Material = material.kind
	info.Version = enc.version
	info.HasPublicKey = enc.public != nil
	return info, nil
}

func parseSPKIEnvelope(der []byte) (asn1.ObjectIdentifier, []byte, error) {
	if len(der) > maxSPKIDER {
		return nil, nil, pqc.ErrInvalidKey
	}
	sp, ok := parseDERSPKISpansCore(der)
	if !ok {
		return nil, nil, pqc.ErrInvalidKey
	}
	oid, err := parseAlgorithmIdentifierNoParams(der[sp.AlgStart:sp.AlgEnd])
	return oid, der[sp.PubStart:sp.PubEnd], err
}

type pkcs8Envelope struct {
	oid     asn1.ObjectIdentifier
	version int
	private []byte
	public  []byte
}

func (enc pkcs8Envelope) validPublicSize(want int) bool {
	return enc.public == nil || len(enc.public) == want
}

func parsePKCS8Envelope(der []byte) (pkcs8Envelope, error) {
	if len(der) > maxPKCS8DER {
		return pkcs8Envelope{}, pqc.ErrInvalidKey
	}
	sp, ok := parseDERPKCS8SpansCore(der)
	if !ok || sp.HasPub != (sp.Version == 1) {
		return pkcs8Envelope{}, pqc.ErrInvalidKey
	}
	oid, err := parseAlgorithmIdentifierNoParams(der[sp.AlgStart:sp.AlgEnd])
	if err != nil {
		return pkcs8Envelope{}, err
	}
	out := pkcs8Envelope{oid: oid, version: sp.Version, private: der[sp.PKStart:sp.PKEnd]}
	if sp.HasPub {
		out.public = der[sp.PubStart:sp.PubEnd]
	}
	return out, nil
}

func parseAlgorithmIdentifierNoParams(algBody []byte) (asn1.ObjectIdentifier, error) {
	if !parseDEROIDOnlyAtCore(algBody, 0, len(algBody)) {
		return nil, pqc.ErrInvalidKey
	}
	var oid asn1.ObjectIdentifier
	rest, err := asn1.Unmarshal(algBody, &oid)
	if err != nil || len(rest) != 0 {
		return nil, pqc.ErrInvalidKey
	}
	canon, err := asn1.Marshal(oid)
	if err != nil || !bytes.Equal(canon, algBody) {
		return nil, pqc.ErrInvalidKey
	}
	return oid, nil
}

func formatFromOID(oid asn1.ObjectIdentifier) (keyFormat, error) {
	if p, ok := mlkemParamsFromOID(oid); ok {
		return mlkemFormat(oid, p), nil
	}
	if p, ok := mldsaParamsFromOID(oid); ok {
		return mldsaFormat(oid, p), nil
	}
	if p, ok := slhdsaParamsFromOID(oid); ok {
		return slhdsaFormat(oid, p), nil
	}
	return fixedFormatFromOID(oid)
}

func fixedFormatFromOID(oid asn1.ObjectIdentifier) (keyFormat, error) {
	switch {
	case oid.Equal(OIDX448()):
		return x448Format(oid), nil
	case oid.Equal(OIDEd448()):
		return ed448Format(oid), nil
	case oid.Equal(OIDMLDSA65Ed25519()):
		return mldsaed25519Format(oid), nil
	case oid.Equal(OIDMLDSA87Ed448()):
		return mldsaed448Format(oid), nil
	default:
		return keyFormat{}, pqc.ErrUnsupportedKeyFormat
	}
}

func x448Format(oid asn1.ObjectIdentifier) keyFormat {
	return keyFormat{
		KeyInfo:    KeyInfo{OID: oid, Algorithm: "X448"},
		publicSize: x448.PublicKeySize, privateSize: x448.SeedSize, layout: layoutSeedOctetString,
	}
}

func ed448Format(oid asn1.ObjectIdentifier) keyFormat {
	return keyFormat{
		KeyInfo:    KeyInfo{OID: oid, Algorithm: "Ed448"},
		publicSize: ed448.PublicKeySize, privateSize: ed448.SeedSize, layout: layoutSeedOctetString,
	}
}
