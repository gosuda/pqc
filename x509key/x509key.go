// Package x509key implements strict ASN.1 DER PKCS#8, SubjectPublicKeyInfo (SPKI),
// and PEM codecs for Tier 1 post-quantum keys (ML-KEM, ML-DSA, SLH-DSA, and RFC 10073 LAMPS composites).
package x509key

import (
	"bytes"
	"crypto/ed25519"
	"crypto/x509/pkix"
	"encoding/asn1"
	"encoding/pem"
	"strings"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/ed448"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/kem/mlkem"
	"gosuda.org/pqc/sign/hybrid/mldsaed25519"
	"gosuda.org/pqc/sign/hybrid/mldsaed448"
	"gosuda.org/pqc/sign/mldsa"
	"gosuda.org/pqc/sign/slhdsa"
)

const (
	pemTypePublicKey  = "PUBLIC KEY"
	pemTypePrivateKey = "PRIVATE KEY"
	derTagImplicit0   = 0x80
)

// Standard NIST CSOR (FIPS 203/204/205) and IETF LAMPS RFC 10073 Object Identifiers.
func OIDMLKEM512() asn1.ObjectIdentifier {
	return asn1.ObjectIdentifier{2, 16, 840, 1, 101, 3, 4, 4, 1}
}

func OIDMLKEM768() asn1.ObjectIdentifier {
	return asn1.ObjectIdentifier{2, 16, 840, 1, 101, 3, 4, 4, 2}
}

func OIDMLKEM1024() asn1.ObjectIdentifier {
	return asn1.ObjectIdentifier{2, 16, 840, 1, 101, 3, 4, 4, 3}
}

func OIDMLDSA44() asn1.ObjectIdentifier {
	return asn1.ObjectIdentifier{2, 16, 840, 1, 101, 3, 4, 3, 17}
}

func OIDMLDSA65() asn1.ObjectIdentifier {
	return asn1.ObjectIdentifier{2, 16, 840, 1, 101, 3, 4, 3, 18}
}

func OIDMLDSA87() asn1.ObjectIdentifier {
	return asn1.ObjectIdentifier{2, 16, 840, 1, 101, 3, 4, 3, 19}
}

func OIDSLHDSASHA2128s() asn1.ObjectIdentifier {
	return asn1.ObjectIdentifier{2, 16, 840, 1, 101, 3, 4, 3, 20}
}

func OIDSLHDSASHA2128f() asn1.ObjectIdentifier {
	return asn1.ObjectIdentifier{2, 16, 840, 1, 101, 3, 4, 3, 21}
}

func OIDSLHDSASHA2192s() asn1.ObjectIdentifier {
	return asn1.ObjectIdentifier{2, 16, 840, 1, 101, 3, 4, 3, 22}
}

func OIDSLHDSASHA2192f() asn1.ObjectIdentifier {
	return asn1.ObjectIdentifier{2, 16, 840, 1, 101, 3, 4, 3, 23}
}

func OIDSLHDSASHA2256s() asn1.ObjectIdentifier {
	return asn1.ObjectIdentifier{2, 16, 840, 1, 101, 3, 4, 3, 24}
}

func OIDSLHDSASHA2256f() asn1.ObjectIdentifier {
	return asn1.ObjectIdentifier{2, 16, 840, 1, 101, 3, 4, 3, 25}
}

func OIDSLHDSASHAKE128s() asn1.ObjectIdentifier {
	return asn1.ObjectIdentifier{2, 16, 840, 1, 101, 3, 4, 3, 26}
}

func OIDSLHDSASHAKE128f() asn1.ObjectIdentifier {
	return asn1.ObjectIdentifier{2, 16, 840, 1, 101, 3, 4, 3, 27}
}

func OIDSLHDSASHAKE192s() asn1.ObjectIdentifier {
	return asn1.ObjectIdentifier{2, 16, 840, 1, 101, 3, 4, 3, 28}
}

func OIDSLHDSASHAKE192f() asn1.ObjectIdentifier {
	return asn1.ObjectIdentifier{2, 16, 840, 1, 101, 3, 4, 3, 29}
}

func OIDSLHDSASHAKE256s() asn1.ObjectIdentifier {
	return asn1.ObjectIdentifier{2, 16, 840, 1, 101, 3, 4, 3, 30}
}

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

// MarshalPKIXPublicKey encodes a Tier 1 public key into strict DER SubjectPublicKeyInfo.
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
	case *mlkem.PublicKey:
		return extractCheckedPK(k != nil, k.Bytes(), mlkemOID, k.Parameters)
	case *mldsa.PublicKey:
		return extractCheckedPK(k != nil, k.Bytes(), mldsaOID, k.Parameters)
	case *slhdsa.PublicKey:
		return extractCheckedPK(k != nil, k.Bytes(), slhdsaOID, k.Parameters)
	case *mldsaed25519.PublicKey:
		return extractCompositePK(k != nil, k.Bytes(), mldsaed25519.PublicKeySize, OIDMLDSA65Ed25519)
	case *mldsaed448.PublicKey:
		return extractCompositePK(k != nil, k.Bytes(), mldsaed448.PublicKeySize, OIDMLDSA87Ed448)
	default:
		return nil, nil, pqc.ErrInvalidKey
	}
}

func extractCompositePK(nonNil bool, raw []byte, wantLen int, oidFn func() asn1.ObjectIdentifier) (asn1.ObjectIdentifier, []byte, error) {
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

// ParsePKIXPublicKey strictly parses a canonical DER SubjectPublicKeyInfo into a Tier 1 public key.
func ParsePKIXPublicKey(der []byte) (any, error) {
	var spki spkiASN1
	rest, err := asn1.Unmarshal(der, &spki)
	if err != nil || len(rest) != 0 {
		return nil, pqc.ErrInvalidKey
	}
	if len(spki.Algo.Parameters.FullBytes) != 0 || spki.PublicKey.BitLength != len(spki.PublicKey.Bytes)*8 {
		return nil, pqc.ErrInvalidKey
	}
	// Re-encode strictly to reject extra inner SEQUENCE elements or non-canonical DER encodings.
	canon, err := asn1.Marshal(spki)
	if err != nil || !bytes.Equal(canon, der) {
		return nil, pqc.ErrInvalidKey
	}
	return decodePublicKeyByOID(spki.Algo.Algorithm, spki.PublicKey.Bytes)
}

func decodePublicKeyByOID(oid asn1.ObjectIdentifier, raw []byte) (any, error) {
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

// MarshalPKCS8PrivateKey encodes a Tier 1 private key into strict DER PKCS#8 (OneAsymmetricKey v0).
// LAMPS composite keys are encoded per RFC 10073 as mldsaSeed || classicalSeed (64B / 89B).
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
	case *mlkem.PrivateKey:
		return extractMLKEMPrivateKey(k)
	case *mldsa.PrivateKey:
		return extractMLDSAPrivateKey(k)
	case *slhdsa.PrivateKey:
		return extractSLHDSAPrivateKey(k)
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

func extractMLKEMPrivateKey(k *mlkem.PrivateKey) (asn1.ObjectIdentifier, []byte, error) {
	if k == nil || k.PublicKey() == nil {
		return nil, nil, pqc.ErrInvalidKey
	}
	oid, ok := mlkemOID(k.Parameters())
	if !ok {
		return nil, nil, pqc.ErrInvalidKey
	}
	seed, err := k.Seed()
	if err != nil {
		return nil, nil, err
	}
	defer subtleext.ClearBytes(seed)
	wrapped, err := wrapImplicitSeed(seed)
	if err != nil {
		return nil, nil, err
	}
	return oid, wrapped, nil
}

func extractMLDSAPrivateKey(k *mldsa.PrivateKey) (asn1.ObjectIdentifier, []byte, error) {
	if k == nil || k.PublicKey() == nil {
		return nil, nil, pqc.ErrInvalidKey
	}
	oid, ok := mldsaOID(k.Parameters())
	if !ok {
		return nil, nil, pqc.ErrInvalidKey
	}
	seed, err := k.Seed()
	if err != nil {
		return nil, nil, err
	}
	defer subtleext.ClearBytes(seed)
	wrapped, err := wrapImplicitSeed(seed)
	if err != nil {
		return nil, nil, err
	}
	return oid, wrapped, nil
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

func wrapImplicitSeed(seed []byte) ([]byte, error) {
	if len(seed) > 127 {
		return nil, pqc.ErrInvalidKey
	}
	out := make([]byte, 2+len(seed))
	out[0] = derTagImplicit0
	out[1] = byte(len(seed)) //nolint:gosec // length verified <= 127 above
	copy(out[2:], seed)
	return out, nil
}

func unwrapImplicitSeed(inner []byte, wantLen int) ([]byte, error) {
	if len(inner) != 2+wantLen || inner[0] != derTagImplicit0 || int(inner[1]) != wantLen {
		return nil, pqc.ErrInvalidKey
	}
	return inner[2:], nil
}

// ParsePKCS8PrivateKey strictly parses a canonical DER PKCS#8 private key into a Tier 1 private key.
func ParsePKCS8PrivateKey(der []byte) (any, error) {
	var pk pkcs8ASN1
	rest, err := asn1.Unmarshal(der, &pk)
	defer subtleext.ClearBytes(pk.PrivateKey)
	if err != nil || len(rest) != 0 {
		return nil, pqc.ErrInvalidKey
	}
	if pk.Version != 0 || len(pk.Algo.Parameters.FullBytes) != 0 {
		return nil, pqc.ErrInvalidKey
	}
	canon, err := asn1.Marshal(pk)
	if err != nil {
		return nil, pqc.ErrInvalidKey
	}
	defer subtleext.ClearBytes(canon)
	if !bytes.Equal(canon, der) {
		return nil, pqc.ErrInvalidKey
	}
	return decodePrivateKeyByOID(pk.Algo.Algorithm, pk.PrivateKey)
}

func decodePrivateKeyByOID(oid asn1.ObjectIdentifier, inner []byte) (any, error) {
	if p, ok := mlkemParamsFromOID(oid); ok {
		return decodeSeedPrivateKey(inner, mlkem.SeedSize, func(seed []byte) (any, error) { return mlkem.NewPrivateKey(p, seed) })
	}
	if p, ok := mldsaParamsFromOID(oid); ok {
		return decodeSeedPrivateKey(inner, mldsa.SeedSize, func(seed []byte) (any, error) { return mldsa.NewPrivateKey(p, seed) })
	}
	if p, ok := slhdsaParamsFromOID(oid); ok {
		return slhdsa.NewPrivateKeyFromExpanded(p, inner)
	}
	return decodeCompositePrivateKeyByOID(oid, inner)
}

func decodeSeedPrivateKey(inner []byte, wantLen int, ctor func([]byte) (any, error)) (any, error) {
	seed, err := unwrapImplicitSeed(inner, wantLen)
	if err != nil {
		return nil, err
	}
	return ctor(seed)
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

// MarshalPublicKeyPEM encodes pub as a PEM "PUBLIC KEY" block.
func MarshalPublicKeyPEM(pub any) ([]byte, error) {
	der, err := MarshalPKIXPublicKey(pub)
	if err != nil {
		return nil, err
	}
	return pem.EncodeToMemory(&pem.Block{Type: pemTypePublicKey, Bytes: der}), nil
}

func validStrictSinglePEM(pemBytes []byte, wantType string) bool {
	trimmed := bytes.TrimSpace(pemBytes)
	begin := "-----BEGIN " + wantType + "-----"
	end := "\n-----END " + wantType + "-----"
	if !bytes.HasPrefix(trimmed, []byte(begin+"\n")) && !bytes.HasPrefix(trimmed, []byte(begin+"\r\n")) {
		return false
	}
	if !bytes.HasSuffix(trimmed, []byte(end)) {
		return false
	}
	return bytes.Count(trimmed, []byte("-----BEGIN ")) == 1 && bytes.Count(trimmed, []byte("-----END ")) == 1
}

// ParsePublicKeyPEM strictly decodes a single PEM "PUBLIC KEY" block with no preamble or trailing data.
func ParsePublicKeyPEM(pemBytes []byte) (any, error) {
	if !validStrictSinglePEM(pemBytes, pemTypePublicKey) {
		return nil, pqc.ErrInvalidKey
	}
	blk, rest := pem.Decode(pemBytes)
	if blk == nil || blk.Type != pemTypePublicKey || len(blk.Headers) != 0 || strings.TrimSpace(string(rest)) != "" {
		return nil, pqc.ErrInvalidKey
	}
	return ParsePKIXPublicKey(blk.Bytes)
}

// MarshalPrivateKeyPEM encodes priv as a PEM "PRIVATE KEY" block.
func MarshalPrivateKeyPEM(priv any) ([]byte, error) {
	der, err := MarshalPKCS8PrivateKey(priv)
	if err != nil {
		return nil, err
	}
	defer subtleext.ClearBytes(der)
	return pem.EncodeToMemory(&pem.Block{Type: pemTypePrivateKey, Bytes: der}), nil
}

// ParsePrivateKeyPEM strictly decodes a single PEM "PRIVATE KEY" block with no preamble or trailing data.
func ParsePrivateKeyPEM(pemBytes []byte) (any, error) {
	if !validStrictSinglePEM(pemBytes, pemTypePrivateKey) {
		return nil, pqc.ErrInvalidKey
	}
	blk, rest := pem.Decode(pemBytes)
	if blk != nil {
		defer subtleext.ClearBytes(blk.Bytes)
	}
	if blk == nil || blk.Type != pemTypePrivateKey || len(blk.Headers) != 0 || strings.TrimSpace(string(rest)) != "" {
		return nil, pqc.ErrInvalidKey
	}
	return ParsePKCS8PrivateKey(blk.Bytes)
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
