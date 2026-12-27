// Package x509key implements strict canonical ASN.1 DER PKCS#8 (RFC 5958 v0/v1),
// SubjectPublicKeyInfo (SPKI), and PEM codecs for Tier 1 post-quantum keys
// (ML-KEM RFC 9935, ML-DSA RFC 9881, SLH-DSA FIPS 205, RFC 10073 LAMPS composites,
// and RFC 8410 X448 and Ed448).
package x509key

import (
	"bytes"
	"crypto/ed25519"
	"crypto/subtle"
	"crypto/x509/pkix"
	"encoding/asn1"
	"errors"

	"gosuda.org/pqc"
	"gosuda.org/pqc/ed448"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/kem/mlkem"
	"gosuda.org/pqc/sign/hybrid/mldsaed25519"
	"gosuda.org/pqc/sign/hybrid/mldsaed448"
	"gosuda.org/pqc/sign/mldsa"
	"gosuda.org/pqc/sign/slhdsa"
	"gosuda.org/pqc/x448"
)

// Standard NIST CSOR (FIPS 203/204/205), RFC 8410 (X448/Ed448), and IETF LAMPS RFC 10073 Object Identifiers.

// OIDX448 returns the RFC 8410 OID for id-X448 (1.3.101.111).
func OIDX448() asn1.ObjectIdentifier {
	return asn1.ObjectIdentifier{1, 3, 101, 111}
}

// OIDEd448 returns the RFC 8410 OID for id-Ed448 (1.3.101.113).
func OIDEd448() asn1.ObjectIdentifier {
	return asn1.ObjectIdentifier{1, 3, 101, 113}
}

// OIDMLKEM512 returns the NIST CSOR OID for ML-KEM-512 (2.16.840.1.101.3.4.4.1).
func OIDMLKEM512() asn1.ObjectIdentifier {
	return asn1.ObjectIdentifier{2, 16, 840, 1, 101, 3, 4, 4, 1}
}

// OIDMLKEM768 returns the NIST CSOR OID for ML-KEM-768 (2.16.840.1.101.3.4.4.2).
func OIDMLKEM768() asn1.ObjectIdentifier {
	return asn1.ObjectIdentifier{2, 16, 840, 1, 101, 3, 4, 4, 2}
}

// OIDMLKEM1024 returns the NIST CSOR OID for ML-KEM-1024 (2.16.840.1.101.3.4.4.3).
func OIDMLKEM1024() asn1.ObjectIdentifier {
	return asn1.ObjectIdentifier{2, 16, 840, 1, 101, 3, 4, 4, 3}
}

// OIDMLDSA44 returns the NIST CSOR OID for ML-DSA-44 (2.16.840.1.101.3.4.3.17).
func OIDMLDSA44() asn1.ObjectIdentifier {
	return asn1.ObjectIdentifier{2, 16, 840, 1, 101, 3, 4, 3, 17}
}

// OIDMLDSA65 returns the NIST CSOR OID for ML-DSA-65 (2.16.840.1.101.3.4.3.18).
func OIDMLDSA65() asn1.ObjectIdentifier {
	return asn1.ObjectIdentifier{2, 16, 840, 1, 101, 3, 4, 3, 18}
}

// OIDMLDSA87 returns the NIST CSOR OID for ML-DSA-87 (2.16.840.1.101.3.4.3.19).
func OIDMLDSA87() asn1.ObjectIdentifier {
	return asn1.ObjectIdentifier{2, 16, 840, 1, 101, 3, 4, 3, 19}
}

// OIDSLHDSASHA2128s returns the NIST CSOR OID for SLH-DSA-SHA2-128s.
func OIDSLHDSASHA2128s() asn1.ObjectIdentifier {
	return asn1.ObjectIdentifier{2, 16, 840, 1, 101, 3, 4, 3, 20}
}

// OIDSLHDSASHA2128f returns the NIST CSOR OID for SLH-DSA-SHA2-128f.
func OIDSLHDSASHA2128f() asn1.ObjectIdentifier {
	return asn1.ObjectIdentifier{2, 16, 840, 1, 101, 3, 4, 3, 21}
}

// OIDSLHDSASHA2192s returns the NIST CSOR OID for SLH-DSA-SHA2-192s.
func OIDSLHDSASHA2192s() asn1.ObjectIdentifier {
	return asn1.ObjectIdentifier{2, 16, 840, 1, 101, 3, 4, 3, 22}
}

// OIDSLHDSASHA2192f returns the NIST CSOR OID for SLH-DSA-SHA2-192f.
func OIDSLHDSASHA2192f() asn1.ObjectIdentifier {
	return asn1.ObjectIdentifier{2, 16, 840, 1, 101, 3, 4, 3, 23}
}

// OIDSLHDSASHA2256s returns the NIST CSOR OID for SLH-DSA-SHA2-256s.
func OIDSLHDSASHA2256s() asn1.ObjectIdentifier {
	return asn1.ObjectIdentifier{2, 16, 840, 1, 101, 3, 4, 3, 24}
}

// OIDSLHDSASHA2256f returns the NIST CSOR OID for SLH-DSA-SHA2-256f.
func OIDSLHDSASHA2256f() asn1.ObjectIdentifier {
	return asn1.ObjectIdentifier{2, 16, 840, 1, 101, 3, 4, 3, 25}
}

// OIDSLHDSASHAKE128s returns the NIST CSOR OID for SLH-DSA-SHAKE-128s.
func OIDSLHDSASHAKE128s() asn1.ObjectIdentifier {
	return asn1.ObjectIdentifier{2, 16, 840, 1, 101, 3, 4, 3, 26}
}

// OIDSLHDSASHAKE128f returns the NIST CSOR OID for SLH-DSA-SHAKE-128f.
func OIDSLHDSASHAKE128f() asn1.ObjectIdentifier {
	return asn1.ObjectIdentifier{2, 16, 840, 1, 101, 3, 4, 3, 27}
}

// OIDSLHDSASHAKE192s returns the NIST CSOR OID for SLH-DSA-SHAKE-192s.
func OIDSLHDSASHAKE192s() asn1.ObjectIdentifier {
	return asn1.ObjectIdentifier{2, 16, 840, 1, 101, 3, 4, 3, 28}
}

// OIDSLHDSASHAKE192f returns the NIST CSOR OID for SLH-DSA-SHAKE-192f.
func OIDSLHDSASHAKE192f() asn1.ObjectIdentifier {
	return asn1.ObjectIdentifier{2, 16, 840, 1, 101, 3, 4, 3, 29}
}

// OIDSLHDSASHAKE256s returns the NIST CSOR OID for SLH-DSA-SHAKE-256s.
func OIDSLHDSASHAKE256s() asn1.ObjectIdentifier {
	return asn1.ObjectIdentifier{2, 16, 840, 1, 101, 3, 4, 3, 30}
}

// OIDSLHDSASHAKE256f returns the NIST CSOR OID for SLH-DSA-SHAKE-256f.
func OIDSLHDSASHAKE256f() asn1.ObjectIdentifier {
	return asn1.ObjectIdentifier{2, 16, 840, 1, 101, 3, 4, 3, 31}
}

// OIDMLDSA65Ed25519 returns the IANA RFC 10073 OID for id-MLDSA65-Ed25519-SHA512 (1.3.6.1.5.5.7.6.48).
func OIDMLDSA65Ed25519() asn1.ObjectIdentifier {
	return asn1.ObjectIdentifier{1, 3, 6, 1, 5, 5, 7, 6, 48}
}

// OIDMLDSA87Ed448 returns the IANA RFC 10073 OID for id-MLDSA87-Ed448-SHAKE256 (1.3.6.1.5.5.7.6.51).
func OIDMLDSA87Ed448() asn1.ObjectIdentifier {
	return asn1.ObjectIdentifier{1, 3, 6, 1, 5, 5, 7, 6, 51}
}

// AlgorithmName returns the canonical algorithm name for a supported X.509 OID.
func AlgorithmName(oid asn1.ObjectIdentifier) (string, bool) {
	if oid.Equal(OIDX448()) {
		return "X448", true
	}
	if oid.Equal(OIDEd448()) {
		return "Ed448", true
	}
	if p, ok := mlkemParamsFromOID(oid); ok {
		return p.String(), true
	}
	if p, ok := mldsaParamsFromOID(oid); ok {
		return p.String(), true
	}
	if p, ok := slhdsaParamsFromOID(oid); ok {
		return p.String(), true
	}
	if oid.Equal(OIDMLDSA65Ed25519()) {
		return "ML-DSA-65+Ed25519", true
	}
	if oid.Equal(OIDMLDSA87Ed448()) {
		return "ML-DSA-87+Ed448", true
	}
	return "", false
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

// MarshalPKIXPublicKey encodes a Tier 1 public key into strict canonical DER SubjectPublicKeyInfo.
func MarshalPKIXPublicKey(pub any) ([]byte, error) {
	oid, raw, err := extractPublicKeyParts(pub)
	if err != nil {
		return nil, err
	}
	return asn1.Marshal(spkiASN1{
		Algo: pkix.AlgorithmIdentifier{Algorithm: oid},
		PublicKey: asn1.BitString{
			Bytes:     raw,
			BitLength: len(raw) * 8,
		},
	})
}

func extractPublicKeyParts(pub any) (asn1.ObjectIdentifier, []byte, error) {
	switch k := pub.(type) {
	case *x448.PublicKey:
		return extractFixedLenPK(k != nil, k.Bytes(), x448.PublicKeySize, OIDX448)
	case *ed448.PublicKey:
		return extractFixedLenPK(k != nil, k.Bytes(), ed448.PublicKeySize, OIDEd448)
	case *mlkem.PublicKey:
		return extractCheckedPK(k != nil, k.Bytes(), mlkemOID, k.Parameters)
	case *mldsa.PublicKey:
		return extractCheckedPK(k != nil, k.Bytes(), mldsaOID, k.Parameters)
	case *slhdsa.PublicKey:
		return extractCheckedPK(k != nil, k.Bytes(), slhdsaOID, k.Parameters)
	case *mldsaed25519.PublicKey:
		return extractFixedLenPK(k != nil, k.Bytes(), mldsaed25519.PublicKeySize, OIDMLDSA65Ed25519)
	case *mldsaed448.PublicKey:
		return extractFixedLenPK(k != nil, k.Bytes(), mldsaed448.PublicKeySize, OIDMLDSA87Ed448)
	default:
		return nil, nil, pqc.ErrInvalidKey
	}
}

func extractFixedLenPK(nonNil bool, raw []byte, wantLen int, oidFn func() asn1.ObjectIdentifier) (asn1.ObjectIdentifier, []byte, error) {
	if !nonNil || len(raw) != wantLen {
		return nil, nil, pqc.ErrInvalidKey
	}
	return oidFn(), raw, nil
}

func extractCheckedPK[P any](nonNil bool, raw []byte, oidFn func(P) (asn1.ObjectIdentifier, bool), paramsFn func() P) (asn1.ObjectIdentifier, []byte, error) {
	if !nonNil || len(raw) == 0 {
		return nil, nil, pqc.ErrInvalidKey
	}
	oid, ok := oidFn(paramsFn())
	if !ok {
		return nil, nil, pqc.ErrInvalidKey
	}
	return oid, raw, nil
}

func parseAlgorithmIdentifierNoParams(algBody []byte) (asn1.ObjectIdentifier, error) {
	tag, _, rest, err := readTLV(algBody)
	if err != nil || tag != derTagOID || len(rest) != 0 {
		return nil, pqc.ErrInvalidKey
	}
	var oid asn1.ObjectIdentifier
	asnRest, err := asn1.Unmarshal(algBody, &oid)
	if err != nil || len(asnRest) != 0 {
		return nil, pqc.ErrInvalidKey
	}
	canon, err := asn1.Marshal(oid)
	if err != nil || !bytes.Equal(canon, algBody) {
		return nil, pqc.ErrInvalidKey
	}
	return oid, nil
}

func parseBitStringNoUnusedBits(src []byte) ([]byte, error) {
	bitTag, bitBody, trailing, err := readTLV(src)
	if err != nil || bitTag != derTagBitString || len(trailing) != 0 || len(bitBody) < 1 || bitBody[0] != 0 {
		return nil, pqc.ErrInvalidKey
	}
	return bitBody[1:], nil
}

// ParsePKIXPublicKey strictly parses a canonical DER SubjectPublicKeyInfo into a Tier 1 public key.
func ParsePKIXPublicKey(der []byte) (any, error) {
	seqBody, err := readExactTLV(der, derTagSequence)
	if err != nil {
		return nil, err
	}
	algTag, algBody, rest, err := readTLV(seqBody)
	if err != nil || algTag != derTagSequence {
		return nil, pqc.ErrInvalidKey
	}
	oid, err := parseAlgorithmIdentifierNoParams(algBody)
	if err != nil {
		return nil, err
	}
	rawPub, err := parseBitStringNoUnusedBits(rest)
	if err != nil {
		return nil, err
	}
	return decodePublicKeyByOID(oid, rawPub)
}

func decodePublicKeyByOID(oid asn1.ObjectIdentifier, raw []byte) (any, error) {
	if oid.Equal(OIDX448()) {
		return x448.NewPublicKey(raw)
	}
	if oid.Equal(OIDEd448()) {
		return ed448.NewPublicKey(raw)
	}
	if p, ok := mlkemParamsFromOID(oid); ok {
		return mlkem.NewPublicKey(p, raw)
	}
	if p, ok := mldsaParamsFromOID(oid); ok {
		return mldsa.NewPublicKey(p, raw)
	}
	if p, ok := slhdsaParamsFromOID(oid); ok {
		return slhdsa.NewPublicKey(p, raw)
	}
	if oid.Equal(OIDMLDSA65Ed25519()) {
		return mldsaed25519.NewPublicKey(raw)
	}
	if oid.Equal(OIDMLDSA87Ed448()) {
		return mldsaed448.NewPublicKey(raw)
	}
	return nil, pqc.ErrUnsupportedSuite
}

// MarshalPKCS8PrivateKey encodes a Tier 1 private key into strict canonical DER PKCS#8 (OneAsymmetricKey v0).
// Seed-backed ML-KEM (RFC 9935) and ML-DSA (RFC 9881) keys encode as [0] IMPLICIT seed; expanded-only
// keys encode as OCTET STRING expandedKey. X448 and Ed448 encode per RFC 8410 (inner OCTET STRING 56B/57B seed).
// LAMPS composite keys encode per RFC 10073 as mldsaSeed || classicalSeed (64B / 89B).
//
//go:noinline
func MarshalPKCS8PrivateKey(priv any) ([]byte, error) {
	oid, inner, err := extractPrivateKeyParts(priv)
	if err != nil {
		return nil, err
	}
	defer subtleext.ClearBytes(inner)
	return asn1.Marshal(pkcs8ASN1{
		Version:    0,
		Algo:       pkix.AlgorithmIdentifier{Algorithm: oid},
		PrivateKey: inner,
	})
}

func extractPrivateKeyParts(priv any) (asn1.ObjectIdentifier, []byte, error) {
	switch k := priv.(type) {
	case *x448.PrivateKey:
		return extractX448PrivateKey(k)
	case *ed448.PrivateKey:
		return extractEd448PrivateKey(k)
	case *mlkem.PrivateKey:
		return extractMLKEMPrivateKey(k)
	case *mldsa.PrivateKey:
		return extractMLDSAPrivateKey(k)
	case *slhdsa.PrivateKey:
		return extractSLHDSAPrivateKey(k)
	default:
		return extractCompositePrivateKeyParts(priv)
	}
}

func extractCompositePrivateKeyParts(priv any) (asn1.ObjectIdentifier, []byte, error) {
	switch k := priv.(type) {
	case *mldsaed25519.PrivateKey:
		if k == nil {
			return nil, nil, pqc.ErrInvalidKey
		}
		return extractCompositeSeeds(OIDMLDSA65Ed25519(), k.ComponentSeeds)
	case *mldsaed448.PrivateKey:
		if k == nil {
			return nil, nil, pqc.ErrInvalidKey
		}
		return extractCompositeSeeds(OIDMLDSA87Ed448(), k.ComponentSeeds)
	default:
		return nil, nil, pqc.ErrInvalidKey
	}
}

//go:noinline
func extractX448PrivateKey(k *x448.PrivateKey) (asn1.ObjectIdentifier, []byte, error) {
	if k == nil {
		return nil, nil, pqc.ErrInvalidKey
	}
	seed, err := k.Seed()
	if err != nil {
		return nil, nil, err
	}
	defer subtleext.ClearBytes(seed)
	return OIDX448(), marshalTLV(derTagOctetString, seed), nil
}

//go:noinline
func extractEd448PrivateKey(k *ed448.PrivateKey) (asn1.ObjectIdentifier, []byte, error) {
	if k == nil {
		return nil, nil, pqc.ErrInvalidKey
	}
	seed, err := k.Seed()
	if err != nil {
		return nil, nil, err
	}
	defer subtleext.ClearBytes(seed)
	return OIDEd448(), marshalTLV(derTagOctetString, seed), nil
}

//go:noinline
func extractMLKEMPrivateKey(k *mlkem.PrivateKey) (asn1.ObjectIdentifier, []byte, error) {
	if k == nil || k.PublicKey() == nil {
		return nil, nil, pqc.ErrInvalidKey
	}
	oid, ok := mlkemOID(k.Parameters())
	if !ok {
		return nil, nil, pqc.ErrInvalidKey
	}
	seed, err := k.Seed()
	if err == nil {
		defer subtleext.ClearBytes(seed)
		return oid, marshalTLV(derTagImplicit0, seed), nil
	}
	if !errors.Is(err, pqc.ErrNoSeed) {
		return nil, nil, err
	}
	exp, err := k.ExpandedBytes()
	if err != nil {
		return nil, nil, err
	}
	defer subtleext.ClearBytes(exp)
	return oid, marshalTLV(derTagOctetString, exp), nil
}

//go:noinline
func extractMLDSAPrivateKey(k *mldsa.PrivateKey) (asn1.ObjectIdentifier, []byte, error) {
	if k == nil || k.PublicKey() == nil {
		return nil, nil, pqc.ErrInvalidKey
	}
	oid, ok := mldsaOID(k.Parameters())
	if !ok {
		return nil, nil, pqc.ErrInvalidKey
	}
	seed, err := k.Seed()
	if err == nil {
		defer subtleext.ClearBytes(seed)
		return oid, marshalTLV(derTagImplicit0, seed), nil
	}
	if !errors.Is(err, pqc.ErrNoSeed) {
		return nil, nil, err
	}
	exp, err := k.ExpandedBytes()
	if err != nil {
		return nil, nil, err
	}
	defer subtleext.ClearBytes(exp)
	return oid, marshalTLV(derTagOctetString, exp), nil
}

func extractSLHDSAPrivateKey(k *slhdsa.PrivateKey) (asn1.ObjectIdentifier, []byte, error) {
	if k == nil || k.PublicKey() == nil {
		return nil, nil, pqc.ErrInvalidKey
	}
	oid, ok := slhdsaOID(k.Parameters())
	if !ok {
		return nil, nil, pqc.ErrInvalidKey
	}
	raw, err := k.ExpandedBytes()
	if err != nil {
		return nil, nil, err
	}
	return oid, raw, nil
}

//go:noinline
func extractCompositeSeeds(oid asn1.ObjectIdentifier, fn func() ([]byte, []byte, error)) (asn1.ObjectIdentifier, []byte, error) {
	pqSeed, tradSeed, err := fn()
	if err != nil {
		return nil, nil, err
	}
	defer subtleext.ClearBytes(pqSeed)
	defer subtleext.ClearBytes(tradSeed)
	out := make([]byte, len(pqSeed)+len(tradSeed))
	copy(out, pqSeed)
	copy(out[len(pqSeed):], tradSeed)
	return oid, out, nil
}

func parseOptionalV1PublicKey(ver int, rest []byte) ([]byte, error) {
	if len(rest) == 0 {
		return nil, nil
	}
	optTag, optVal, tail, err := readTLV(rest)
	if err != nil || len(tail) != 0 || optTag == derTagAttributes || optTag != derTagImplicit1 || ver == 0 {
		return nil, pqc.ErrInvalidKey
	}
	if len(optVal) < 1 || optVal[0] != 0 {
		return nil, pqc.ErrInvalidKey
	}
	return optVal[1:], nil
}

func parsePKCS8VersionAndOID(der []byte) (ver int, oid asn1.ObjectIdentifier, rest []byte, err error) {
	seqBody, err := readExactTLV(der, derTagSequence)
	if err != nil {
		return 0, nil, nil, err
	}
	ver, rest, err = readSmallNonNegInt(seqBody)
	if err != nil || (ver != 0 && ver != 1) {
		return 0, nil, nil, pqc.ErrInvalidKey
	}
	algTag, algBody, rest, err := readTLV(rest)
	if err != nil || algTag != derTagSequence {
		return 0, nil, nil, pqc.ErrInvalidKey
	}
	oid, err = parseAlgorithmIdentifierNoParams(algBody)
	if err != nil {
		return 0, nil, nil, err
	}
	return ver, oid, rest, nil
}

func parsePKCS8Envelope(der []byte) (oid asn1.ObjectIdentifier, pkBytes, wantPub []byte, err error) {
	ver, oid, rest, err := parsePKCS8VersionAndOID(der)
	if err != nil {
		return nil, nil, nil, err
	}
	pkTag, pkBytes, rest, err := readTLV(rest)
	if err != nil || pkTag != derTagOctetString {
		return nil, nil, nil, pqc.ErrInvalidKey
	}
	wantPub, err = parseOptionalV1PublicKey(ver, rest)
	if err != nil {
		return nil, nil, nil, err
	}
	return oid, pkBytes, wantPub, nil
}

// ParsePKCS8PrivateKey strictly parses a canonical DER PKCS#8 (OneAsymmetricKey v0 or v1)
// private key into a Tier 1 private key.
// Rejects [0] IMPLICIT Attributes, rejects [1] publicKey in v0, verifies [1] publicKey in v1
// against the derived public key, and supports all three RFC 9881/9935 CHOICE forms for ML-DSA/ML-KEM.
func ParsePKCS8PrivateKey(der []byte) (any, error) {
	oid, pkBytes, wantPub, err := parsePKCS8Envelope(der)
	if err != nil {
		return nil, err
	}
	priv, err := decodePrivateKeyByOID(oid, pkBytes)
	if err != nil {
		return nil, err
	}
	if wantPub != nil {
		if err := verifyV1PublicKey(priv, wantPub); err != nil {
			destroyPrivateKey(priv)
			return nil, err
		}
	}
	return priv, nil
}

func v1DerivedPublicKeyBytes(priv any) ([]byte, bool) {
	switch k := priv.(type) {
	case *x448.PrivateKey:
		return k.PublicKey().Bytes(), true
	case *ed448.PrivateKey:
		return k.PublicKey().Bytes(), true
	case *mlkem.PrivateKey:
		return k.PublicKey().Bytes(), true
	case *mldsa.PrivateKey:
		return k.PublicKey().Bytes(), true
	case *slhdsa.PrivateKey:
		return k.PublicKey().Bytes(), true
	case *mldsaed25519.PrivateKey:
		return k.PublicKey().Bytes(), true
	case *mldsaed448.PrivateKey:
		return k.PublicKey().Bytes(), true
	default:
		return nil, false
	}
}

func verifyV1PublicKey(priv any, wantPub []byte) error {
	gotPub, ok := v1DerivedPublicKeyBytes(priv)
	if !ok || len(gotPub) == 0 || subtle.ConstantTimeCompare(gotPub, wantPub) != 1 {
		return pqc.ErrInvalidKey
	}
	return nil
}

func destroyPrivateKey(priv any) {
	if d, ok := priv.(interface{ Destroy() }); ok {
		d.Destroy()
	}
}

func decodePrivateKeyByOID(oid asn1.ObjectIdentifier, inner []byte) (any, error) {
	if oid.Equal(OIDX448()) {
		seed, err := readExactTLV(inner, derTagOctetString)
		if err != nil {
			return nil, pqc.ErrInvalidKey
		}
		return x448.NewPrivateKey(seed)
	}
	if oid.Equal(OIDEd448()) {
		seed, err := readExactTLV(inner, derTagOctetString)
		if err != nil {
			return nil, pqc.ErrInvalidKey
		}
		return ed448.NewPrivateKey(seed)
	}
	if p, ok := mlkemParamsFromOID(oid); ok {
		return decodeRFCChoiceMLKEM(p, inner)
	}
	if p, ok := mldsaParamsFromOID(oid); ok {
		return decodeRFCChoiceMLDSA(p, inner)
	}
	if p, ok := slhdsaParamsFromOID(oid); ok {
		return slhdsa.NewPrivateKeyFromExpanded(p, inner)
	}
	return decodeCompositePrivateKeyByOID(oid, inner)
}

func parseBothChoiceSequence(seqBody []byte) (seed, expanded []byte, err error) {
	t1, seed, rest, err := readTLV(seqBody)
	if err != nil || t1 != derTagOctetString {
		return nil, nil, pqc.ErrInvalidKey
	}
	t2, expanded, tail, err := readTLV(rest)
	if err != nil || t2 != derTagOctetString || len(tail) != 0 {
		return nil, nil, pqc.ErrInvalidKey
	}
	return seed, expanded, nil
}

type rfcChoiceKey interface {
	ExpandedBytes() ([]byte, error)
	Destroy()
}

type rfcChoiceCodec struct {
	fromSeed     func([]byte) (rfcChoiceKey, error)
	fromExpanded func([]byte) (rfcChoiceKey, error)
}

//go:noinline
func decodeRFCChoiceBoth(fromSeed func([]byte) (rfcChoiceKey, error), val []byte) (rfcChoiceKey, error) {
	seed, expanded, err := parseBothChoiceSequence(val)
	if err != nil {
		return nil, err
	}
	derived, err := fromSeed(seed)
	if err != nil {
		return nil, err
	}
	derivedExp, err := derived.ExpandedBytes()
	if err != nil {
		derived.Destroy()
		return nil, err
	}
	defer subtleext.ClearBytes(derivedExp)
	if subtle.ConstantTimeCompare(derivedExp, expanded) != 1 {
		derived.Destroy()
		return nil, pqc.ErrInvalidKey
	}
	return derived, nil
}

func decodeRFCChoice(codec rfcChoiceCodec, inner []byte) (rfcChoiceKey, error) {
	tag, val, rest, err := readTLV(inner)
	if err != nil || len(rest) != 0 {
		return nil, pqc.ErrInvalidKey
	}
	switch tag {
	case derTagImplicit0:
		return codec.fromSeed(val)
	case derTagOctetString:
		return codec.fromExpanded(val)
	case derTagSequence:
		return decodeRFCChoiceBoth(codec.fromSeed, val)
	default:
		return nil, pqc.ErrInvalidKey
	}
}

func decodeRFCChoiceMLKEM(p mlkem.Parameters, inner []byte) (*mlkem.PrivateKey, error) {
	k, err := decodeRFCChoice(rfcChoiceCodec{
		fromSeed:     func(s []byte) (rfcChoiceKey, error) { return mlkem.NewPrivateKey(p, s) },
		fromExpanded: func(e []byte) (rfcChoiceKey, error) { return mlkem.NewPrivateKeyFromExpanded(p, e) },
	}, inner)
	if err != nil {
		return nil, err
	}
	out, ok := k.(*mlkem.PrivateKey)
	if !ok {
		return nil, pqc.ErrInvalidKey
	}
	return out, nil
}

func decodeRFCChoiceMLDSA(p mldsa.Parameters, inner []byte) (*mldsa.PrivateKey, error) {
	k, err := decodeRFCChoice(rfcChoiceCodec{
		fromSeed:     func(s []byte) (rfcChoiceKey, error) { return mldsa.NewPrivateKey(p, s) },
		fromExpanded: func(e []byte) (rfcChoiceKey, error) { return mldsa.NewPrivateKeyFromExpanded(p, e) },
	}, inner)
	if err != nil {
		return nil, err
	}
	out, ok := k.(*mldsa.PrivateKey)
	if !ok {
		return nil, pqc.ErrInvalidKey
	}
	return out, nil
}

func decodeCompositePrivateKeyByOID(oid asn1.ObjectIdentifier, inner []byte) (any, error) {
	if oid.Equal(OIDMLDSA65Ed25519()) {
		if len(inner) != mldsa.SeedSize+ed25519.SeedSize {
			return nil, pqc.ErrInvalidKey
		}
		return mldsaed25519.NewPrivateKeyFromComponentSeeds(inner[:mldsa.SeedSize], inner[mldsa.SeedSize:])
	}
	if oid.Equal(OIDMLDSA87Ed448()) {
		if len(inner) != mldsa.SeedSize+ed448.SeedSize {
			return nil, pqc.ErrInvalidKey
		}
		return mldsaed448.NewPrivateKeyFromComponentSeeds(inner[:mldsa.SeedSize], inner[mldsa.SeedSize:])
	}
	return nil, pqc.ErrUnsupportedSuite
}

func mlkemOID(p mlkem.Parameters) (asn1.ObjectIdentifier, bool) {
	switch p {
	case mlkem.MLKEM512():
		return OIDMLKEM512(), true
	case mlkem.MLKEM768():
		return OIDMLKEM768(), true
	case mlkem.MLKEM1024():
		return OIDMLKEM1024(), true
	default:
		return nil, false
	}
}

func mlkemParamsFromOID(oid asn1.ObjectIdentifier) (mlkem.Parameters, bool) {
	switch {
	case oid.Equal(OIDMLKEM512()):
		return mlkem.MLKEM512(), true
	case oid.Equal(OIDMLKEM768()):
		return mlkem.MLKEM768(), true
	case oid.Equal(OIDMLKEM1024()):
		return mlkem.MLKEM1024(), true
	default:
		return mlkem.Parameters{}, false
	}
}

func mldsaOID(p mldsa.Parameters) (asn1.ObjectIdentifier, bool) {
	switch p {
	case mldsa.MLDSA44():
		return OIDMLDSA44(), true
	case mldsa.MLDSA65():
		return OIDMLDSA65(), true
	case mldsa.MLDSA87():
		return OIDMLDSA87(), true
	default:
		return nil, false
	}
}

func mldsaParamsFromOID(oid asn1.ObjectIdentifier) (mldsa.Parameters, bool) {
	switch {
	case oid.Equal(OIDMLDSA44()):
		return mldsa.MLDSA44(), true
	case oid.Equal(OIDMLDSA65()):
		return mldsa.MLDSA65(), true
	case oid.Equal(OIDMLDSA87()):
		return mldsa.MLDSA87(), true
	default:
		return mldsa.Parameters{}, false
	}
}

type slhOIDEntry struct {
	params slhdsa.Parameters
	oidFn  func() asn1.ObjectIdentifier
}

func slhOIDTable() [12]slhOIDEntry {
	return [12]slhOIDEntry{
		{slhdsa.SLHDSASHA2_128s(), OIDSLHDSASHA2128s},
		{slhdsa.SLHDSASHA2_128f(), OIDSLHDSASHA2128f},
		{slhdsa.SLHDSASHA2_192s(), OIDSLHDSASHA2192s},
		{slhdsa.SLHDSASHA2_192f(), OIDSLHDSASHA2192f},
		{slhdsa.SLHDSASHA2_256s(), OIDSLHDSASHA2256s},
		{slhdsa.SLHDSASHA2_256f(), OIDSLHDSASHA2256f},
		{slhdsa.SLHDSASHAKE_128s(), OIDSLHDSASHAKE128s},
		{slhdsa.SLHDSASHAKE_128f(), OIDSLHDSASHAKE128f},
		{slhdsa.SLHDSASHAKE_192s(), OIDSLHDSASHAKE192s},
		{slhdsa.SLHDSASHAKE_192f(), OIDSLHDSASHAKE192f},
		{slhdsa.SLHDSASHAKE_256s(), OIDSLHDSASHAKE256s},
		{slhdsa.SLHDSASHAKE_256f(), OIDSLHDSASHAKE256f},
	}
}

func slhdsaOID(p slhdsa.Parameters) (asn1.ObjectIdentifier, bool) {
	tbl := slhOIDTable()
	for i := range tbl {
		if tbl[i].params == p {
			return tbl[i].oidFn(), true
		}
	}
	return nil, false
}

func slhdsaParamsFromOID(oid asn1.ObjectIdentifier) (slhdsa.Parameters, bool) {
	tbl := slhOIDTable()
	for i := range tbl {
		if oid.Equal(tbl[i].oidFn()) {
			return tbl[i].params, true
		}
	}
	return slhdsa.Parameters{}, false
}
