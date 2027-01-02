package mlkem

import "gosuda.org/pqc"

// FIPS 203 ML-KEM key, ciphertext, seed, and shared-secret sizes in bytes.
const (
	// SeedSize is the FIPS 203 ML-KEM decapsulation key seed length in bytes (d || z).
	SeedSize = 64
	// SharedKeySize is the FIPS 203 ML-KEM shared secret length in bytes.
	SharedKeySize = 32
	// EncapsulationSeedSize is the randomness length in bytes for deterministic encapsulation KATs.
	EncapsulationSeedSize = 32

	MLKEM512PublicKeySize  = 800
	MLKEM768PublicKeySize  = 1184
	MLKEM1024PublicKeySize = 1568

	MLKEM512CiphertextSize  = 768
	MLKEM768CiphertextSize  = 1088
	MLKEM1024CiphertextSize = 1568

	MLKEM512ExpandedKeySize  = 1632
	MLKEM768ExpandedKeySize  = 2400
	MLKEM1024ExpandedKeySize = 3168
)

type paramID uint8

const (
	paramInvalid paramID = iota
	param512
	param768
	param1024
)

// Parameters identifies a FIPS 203 ML-KEM parameter set.
type Parameters struct {
	id paramID
}

// MLKEM512 returns the FIPS 203 ML-KEM-512 parameter set (NIST Category 1).
func MLKEM512() Parameters { return Parameters{id: param512} }

// MLKEM768 returns the FIPS 203 ML-KEM-768 parameter set (NIST Category 3).
func MLKEM768() Parameters { return Parameters{id: param768} }

// MLKEM1024 returns the FIPS 203 ML-KEM-1024 parameter set (NIST Category 5).
func MLKEM1024() Parameters { return Parameters{id: param1024} }

type paramSpec struct {
	name     string
	k        int
	eta1     int
	du       int
	dv       int
	pkSize   int
	ctSize   int
	dkSize   int
	dkPKELen int
}

var paramTable = [4]paramSpec{
	param512:  {name: "ML-KEM-512", k: 2, eta1: 3, du: 10, dv: 4, pkSize: MLKEM512PublicKeySize, ctSize: MLKEM512CiphertextSize, dkSize: MLKEM512ExpandedKeySize, dkPKELen: 768},
	param768:  {name: "ML-KEM-768", k: 3, eta1: 2, du: 10, dv: 4, pkSize: MLKEM768PublicKeySize, ctSize: MLKEM768CiphertextSize, dkSize: MLKEM768ExpandedKeySize, dkPKELen: 1152},
	param1024: {name: "ML-KEM-1024", k: 4, eta1: 2, du: 11, dv: 5, pkSize: MLKEM1024PublicKeySize, ctSize: MLKEM1024CiphertextSize, dkSize: MLKEM1024ExpandedKeySize, dkPKELen: 1536},
}

// tableIndex is used after the parameter set has been validated. Keeping the
// index within the four slots makes that bound independent of the caller.
func (p Parameters) tableIndex() paramID {
	return p.id % paramID(len(paramTable))
}

func (p Parameters) valid() bool {
	return p.id >= param512 && p.id <= param1024
}

func (p Parameters) spec() (paramSpec, error) {
	if !p.valid() {
		return paramSpec{}, pqc.ErrInvalidKey
	}
	return paramTable[p.id], nil
}

// String returns the canonical FIPS 203 parameter set name.
func (p Parameters) String() string {
	s, err := p.spec()
	if err != nil {
		return "ML-KEM-invalid"
	}
	return s.name
}

// PublicKeySize returns the encoded encapsulation key length in bytes.
func (p Parameters) PublicKeySize() int {
	s, _ := p.spec()
	return s.pkSize
}

// ExpandedPrivateKeySize returns the expanded FIPS 203 decapsulation key length in bytes.
func (p Parameters) ExpandedPrivateKeySize() int {
	s, _ := p.spec()
	return s.dkSize
}

// CiphertextSize returns the ciphertext length in bytes.
func (p Parameters) CiphertextSize() int {
	s, _ := p.spec()
	return s.ctSize
}

// Name returns the canonical FIPS 203 parameter set name.
func (p Parameters) Name() string {
	return p.String()
}

// SeedSize returns the 64-byte FIPS 203 seed length (d || z), or 0 for invalid parameters.
func (p Parameters) SeedSize() int {
	if _, err := p.spec(); err != nil {
		return 0
	}
	return SeedSize
}

// Security returns the security metadata for p, or a zero value for invalid parameters.
func (p Parameters) Security() pqc.Security {
	switch p.id {
	case param512:
		return pqc.Security{
			Category:      pqc.Category1,
			IND:           pqc.INDCCA2,
			Reject:        pqc.RejectImplicit,
			ClassicalBits: 128,
			ConstantTime:  true,
			FIPS:          pqc.FIPSNone,
			Status:        pqc.StatusFinal,
			Assumptions:   pqc.AssumptionStructuredLattice,
			Attrs:         pqc.AttrHonBindKCT | pqc.AttrHonBindKPK,
		}
	case param768:
		return pqc.Security{
			Category:      pqc.Category3,
			IND:           pqc.INDCCA2,
			Reject:        pqc.RejectImplicit,
			ClassicalBits: 192,
			ConstantTime:  true,
			FIPS:          pqc.FIPSOnly,
			Status:        pqc.StatusFinal,
			Assumptions:   pqc.AssumptionStructuredLattice,
			Attrs:         pqc.AttrHonBindKCT | pqc.AttrHonBindKPK,
		}
	case param1024:
		return pqc.Security{
			Category:      pqc.Category5,
			IND:           pqc.INDCCA2,
			Reject:        pqc.RejectImplicit,
			ClassicalBits: 256,
			ConstantTime:  true,
			FIPS:          pqc.FIPSOnly,
			Status:        pqc.StatusFinal,
			Assumptions:   pqc.AssumptionStructuredLattice,
			Attrs:         pqc.AttrHonBindKCT | pqc.AttrHonBindKPK,
		}
	default:
		return pqc.Security{}
	}
}

// SharedKeySize returns the 32-byte shared secret length.
func (p Parameters) SharedKeySize() int {
	if _, err := p.spec(); err != nil {
		return 0
	}
	return SharedKeySize
}
