package mldsa

import "gosuda.org/pqc"

// FIPS 204 ML-DSA key, signature, seed, and ExternalMu sizes in bytes.
const (
	// SeedSize is the 32-byte FIPS 204 ML-DSA private key seed length (xi).
	SeedSize = 32
	// MuSize is the 64-byte FIPS 204 ExternalMu message representative length.
	MuSize = 64

	MLDSA44PublicKeySize = 1312
	MLDSA65PublicKeySize = 1952
	MLDSA87PublicKeySize = 2592

	MLDSA44ExpandedKeySize = 2560
	MLDSA65ExpandedKeySize = 4032
	MLDSA87ExpandedKeySize = 4896

	MLDSA44SignatureSize = 2420
	MLDSA65SignatureSize = 3309
	MLDSA87SignatureSize = 4627
)

type paramID uint8

const (
	paramInvalid paramID = iota
	param44
	param65
	param87
)

// Parameters identifies a FIPS 204 ML-DSA parameter set.
type Parameters struct {
	id paramID
}

// MLDSA44 returns the FIPS 204 ML-DSA-44 parameter set (NIST Category 2).
func MLDSA44() Parameters { return Parameters{id: param44} }

// MLDSA65 returns the FIPS 204 ML-DSA-65 parameter set (NIST Category 3).
func MLDSA65() Parameters { return Parameters{id: param65} }

// MLDSA87 returns the FIPS 204 ML-DSA-87 parameter set (NIST Category 5).
func MLDSA87() Parameters { return Parameters{id: param87} }

type paramSpec struct {
	name         string
	k            int
	l            int
	eta          int32
	tau          int
	beta         int32
	gamma1       int32
	gamma2       int32
	omega        int
	ctildeBytes  int
	polyEtaBytes int
	polyZBytes   int
	polyW1Bytes  int
	pkSize       int
	skSize       int
	sigSize      int
}

var paramTable = [4]paramSpec{
	param44: {
		name: "ML-DSA-44", k: 4, l: 4, eta: 2, tau: 39, beta: 78,
		gamma1: 1 << 17, gamma2: 95232, omega: 80, ctildeBytes: 32,
		polyEtaBytes: 96, polyZBytes: 576, polyW1Bytes: 192,
		pkSize: MLDSA44PublicKeySize, skSize: MLDSA44ExpandedKeySize, sigSize: MLDSA44SignatureSize,
	},
	param65: {
		name: "ML-DSA-65", k: 6, l: 5, eta: 4, tau: 49, beta: 196,
		gamma1: 1 << 19, gamma2: 261888, omega: 55, ctildeBytes: 48,
		polyEtaBytes: 128, polyZBytes: 640, polyW1Bytes: 128,
		pkSize: MLDSA65PublicKeySize, skSize: MLDSA65ExpandedKeySize, sigSize: MLDSA65SignatureSize,
	},
	param87: {
		name: "ML-DSA-87", k: 8, l: 7, eta: 2, tau: 60, beta: 120,
		gamma1: 1 << 19, gamma2: 261888, omega: 75, ctildeBytes: 64,
		polyEtaBytes: 96, polyZBytes: 640, polyW1Bytes: 128,
		pkSize: MLDSA87PublicKeySize, skSize: MLDSA87ExpandedKeySize, sigSize: MLDSA87SignatureSize,
	},
}

func (p Parameters) spec() (paramSpec, error) {
	if p.id < param44 || p.id > param87 {
		return paramSpec{}, pqc.ErrInvalidKey
	}
	return paramTable[p.id], nil
}

// String returns the canonical FIPS 204 parameter set name.
func (p Parameters) String() string {
	s, err := p.spec()
	if err != nil {
		return "ML-DSA-invalid"
	}
	return s.name
}

// PublicKeySize returns the encoded public key length in bytes.
func (p Parameters) PublicKeySize() int { s, _ := p.spec(); return s.pkSize }

// SeedSize returns the FIPS 204 seed length for p, or zero for invalid parameters.
func (p Parameters) SeedSize() int {
	if _, err := p.spec(); err != nil {
		return 0
	}
	return SeedSize
}

// ExpandedPrivateKeySize returns the expanded FIPS 204 secret key length in bytes.
func (p Parameters) ExpandedPrivateKeySize() int { s, _ := p.spec(); return s.skSize }

// SignatureSize returns the fixed signature length in bytes.
func (p Parameters) SignatureSize() int { s, _ := p.spec(); return s.sigSize }

// Security returns the security metadata for p, or a zero value for invalid parameters.
// FIPS 204 ML-DSA-44 (NIST Category 2) conservatively reports pqc.Category1
// because pqc.Category defines Categories 1, 3, and 5.
func (p Parameters) Security() pqc.Security {
	var cat pqc.Category
	var bits int
	switch p.id {
	case param44:
		cat = pqc.Category1
		bits = 128
	case param65:
		cat = pqc.Category3
		bits = 192
	case param87:
		cat = pqc.Category5
		bits = 256
	default:
		return pqc.Security{}
	}
	return pqc.Security{
		Category:      cat,
		IND:           pqc.INDNone,
		Reject:        pqc.RejectExplicit,
		ClassicalBits: bits,
		ConstantTime:  true,
		FIPS:          mldsaFIPSMode(),
		Status:        pqc.StatusFinal,
		Assumptions:   pqc.AssumptionStructuredLattice,
		Attrs:         pqc.AttrEUFCMA | pqc.AttrSUFCMA | pqc.AttrBUFF,
	}
}
