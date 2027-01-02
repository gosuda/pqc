package x509key

import (
	"crypto/ed25519"
	"encoding/asn1"
	"slices"

	"gosuda.org/pqc"
	"gosuda.org/pqc/curve/ed448"
	"gosuda.org/pqc/curve/x448"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/kem/mlkem"
	"gosuda.org/pqc/sign/hybrid/mldsaed25519"
	"gosuda.org/pqc/sign/hybrid/mldsaed448"
	"gosuda.org/pqc/sign/mldsa"
	"gosuda.org/pqc/sign/slhdsa"
)

// MLKEM returns the RFC 9935 codec for p.
func MLKEM(p mlkem.Parameters) Codec[*mlkem.PublicKey, *mlkem.PrivateKey] {
	oid, ok := mlkemOID(p)
	if !ok {
		return Codec[*mlkem.PublicKey, *mlkem.PrivateKey]{}
	}
	return Codec[*mlkem.PublicKey, *mlkem.PrivateKey]{
		format:       mlkemFormat(oid, p),
		matchPublic:  func(pk *mlkem.PublicKey) error { return matchParameters(pk.Parameters(), p) },
		importPublic: p.ImportPublicKey, importSeed: p.ImportSeed, importExpanded: p.ImportExpandedKey,
		exportSeed: (*mlkem.PrivateKey).ExportSeed, exportExpanded: (*mlkem.PrivateKey).ExportExpanded,
	}
}

func mlkemFormat(oid asn1.ObjectIdentifier, p mlkem.Parameters) keyFormat {
	return keyFormat{
		KeyInfo:    KeyInfo{OID: oid, Algorithm: p.String(), MLKEM: p},
		publicSize: p.PublicKeySize(), seedSize: p.SeedSize(), privateSize: p.ExpandedPrivateKeySize(),
		layout: layoutChoice,
	}
}

// MLDSA returns the RFC 9881 codec for p.
func MLDSA(p mldsa.Parameters) Codec[*mldsa.PublicKey, *mldsa.PrivateKey] {
	oid, ok := mldsaOID(p)
	if !ok {
		return Codec[*mldsa.PublicKey, *mldsa.PrivateKey]{}
	}
	return Codec[*mldsa.PublicKey, *mldsa.PrivateKey]{
		format:       mldsaFormat(oid, p),
		matchPublic:  func(pk *mldsa.PublicKey) error { return matchParameters(pk.Parameters(), p) },
		importPublic: p.ImportPublicKey, importSeed: p.ImportSeed, importExpanded: p.ImportExpandedKey,
		exportSeed: (*mldsa.PrivateKey).ExportSeed, exportExpanded: (*mldsa.PrivateKey).ExportExpanded,
	}
}

func mldsaFormat(oid asn1.ObjectIdentifier, p mldsa.Parameters) keyFormat {
	return keyFormat{
		KeyInfo:    KeyInfo{OID: oid, Algorithm: p.String(), MLDSA: p},
		publicSize: p.PublicKeySize(), seedSize: p.SeedSize(), privateSize: p.ExpandedPrivateKeySize(),
		layout: layoutChoice,
	}
}

func matchParameters[P comparable](got, want P) error {
	var zero P
	if got == zero {
		return pqc.ErrInvalidKey
	}
	if got != want {
		return pqc.ErrSuiteMismatch
	}
	return nil
}

// SLHDSA returns the RFC 9909 codec for p, including its signature mode.
// Unbound parameters select the pure OID. Imported keys are always bound to
// the mode in the OID. Only the pre-hashes assigned by RFC 9909 are supported.
func SLHDSA(p slhdsa.Parameters) Codec[*slhdsa.PublicKey, *slhdsa.PrivateKey] {
	if p.PublicKeySize() == 0 {
		return Codec[*slhdsa.PublicKey, *slhdsa.PrivateKey]{}
	}
	oid := slhdsaOID(p)
	if oid == nil {
		return Codec[*slhdsa.PublicKey, *slhdsa.PrivateKey]{err: pqc.ErrUnsupportedKeyFormat}
	}
	bound, _ := slhdsaParamsFromOID(oid)
	return Codec[*slhdsa.PublicKey, *slhdsa.PrivateKey]{
		format: slhdsaFormat(oid, bound),
		matchPublic: func(pk *slhdsa.PublicKey) error {
			got := pk.Parameters()
			if got == p {
				return nil
			}
			return matchParameters(got, bound)
		},
		importPublic: bound.ImportPublicKey, importExpanded: bound.ImportExpandedKey,
		exportExpanded: (*slhdsa.PrivateKey).ExportExpanded,
	}
}

func slhdsaFormat(oid asn1.ObjectIdentifier, p slhdsa.Parameters) keyFormat {
	return keyFormat{
		KeyInfo:    KeyInfo{OID: oid, Algorithm: p.String(), SLHDSA: p},
		publicSize: p.PublicKeySize(), privateSize: p.ExpandedPrivateKeySize(), layout: layoutExpandedRaw,
	}
}

// X448 returns the RFC 8410 X448 codec.
func X448() Codec[*x448.PublicKey, *x448.PrivateKey] {
	return Codec[*x448.PublicKey, *x448.PrivateKey]{
		format: x448Format(OIDX448()), importPublic: x448.ImportPublicKey,
		importSeed: x448.ImportSeed, exportSeed: (*x448.PrivateKey).ExportSeed,
	}
}

// Ed448 returns the RFC 8410 Ed448 codec.
func Ed448() Codec[*ed448.PublicKey, *ed448.PrivateKey] {
	return Codec[*ed448.PublicKey, *ed448.PrivateKey]{
		format: ed448Format(OIDEd448()), importPublic: ed448.ImportPublicKey,
		importSeed: ed448.ImportSeed, exportSeed: (*ed448.PrivateKey).ExportSeed,
	}
}

// MLDSA65Ed25519 returns the RFC 10073 MLDSA65-Ed25519-SHA512 codec.
func MLDSA65Ed25519() Codec[*mldsaed25519.PublicKey, *mldsaed25519.PrivateKey] {
	return Codec[*mldsaed25519.PublicKey, *mldsaed25519.PrivateKey]{
		format: mldsaed25519Format(OIDMLDSA65Ed25519()), importPublic: mldsaed25519.ImportPublicKey,
		importComponents: mldsaed25519.ImportComponentSeeds,
		exportSeed: func(sk *mldsaed25519.PrivateKey) ([]byte, error) {
			return joinComponentSeeds(sk.ExportComponentSeeds())
		},
	}
}

func mldsaed25519Format(oid asn1.ObjectIdentifier) keyFormat {
	return keyFormat{
		KeyInfo:    KeyInfo{OID: oid, Algorithm: "ML-DSA-65+Ed25519"},
		publicSize: mldsaed25519.PublicKeySize, privateSize: ed25519.SeedSize, layout: layoutComponentSeeds,
	}
}

// MLDSA87Ed448 returns the RFC 10073 MLDSA87-Ed448-SHAKE256 codec.
func MLDSA87Ed448() Codec[*mldsaed448.PublicKey, *mldsaed448.PrivateKey] {
	return Codec[*mldsaed448.PublicKey, *mldsaed448.PrivateKey]{
		format: mldsaed448Format(OIDMLDSA87Ed448()), importPublic: mldsaed448.ImportPublicKey,
		importComponents: mldsaed448.ImportComponentSeeds,
		exportSeed: func(sk *mldsaed448.PrivateKey) ([]byte, error) {
			return joinComponentSeeds(sk.ExportComponentSeeds())
		},
	}
}

func mldsaed448Format(oid asn1.ObjectIdentifier) keyFormat {
	return keyFormat{
		KeyInfo:    KeyInfo{OID: oid, Algorithm: "ML-DSA-87+Ed448"},
		publicSize: mldsaed448.PublicKeySize, privateSize: ed448.SeedSize, layout: layoutComponentSeeds,
	}
}

//go:noinline
func joinComponentSeeds(pqSeed, traditionalSeed []byte, err error) ([]byte, error) {
	if err != nil {
		return nil, err
	}
	defer subtleext.ClearBytes(pqSeed)
	defer subtleext.ClearBytes(traditionalSeed)
	return slices.Concat(pqSeed, traditionalSeed), nil
}
