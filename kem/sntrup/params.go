package sntrup

import "gosuda.org/pqc"

// Parameters identifies a Streamlined NTRU Prime parameter set.
type Parameters struct {
	id           uint8
	name         string
	p            int
	q            int
	w            int
	q12          int
	rqBytes      int
	roundedBytes int
	smallBytes   int
	pkBytes      int
	ctBytes      int
	skBytes      int
}

const (
	paramID761  uint8 = 1
	paramID1013 uint8 = 2
	paramID1277 uint8 = 3

	// SharedKeySize is the 32-byte shared secret size for all sntrup sets.
	SharedKeySize = 32
	// SeedSize is the 32-byte deterministic keygen seed size.
	SeedSize = 32
	// EncapsSeedSize is the deterministic encapsulation seed size for KATs.
	EncapsSeedSize = 32

	maxP          = 1277
	maxSmallBytes = 320
	maxPKBytes    = 2067
	maxCTBytes    = 1847
	maxSKBytes    = 3059
)

// SNTRUP761 returns the Streamlined NTRU Prime 761 parameter set (p=761, q=4591, w=286).
func SNTRUP761() Parameters {
	return Parameters{
		id: paramID761, name: "sntrup761",
		p: 761, q: 4591, w: 286, q12: 2295,
		rqBytes: 1158, roundedBytes: 1007, smallBytes: 191,
		pkBytes: 1158, ctBytes: 1039, skBytes: 1763,
	}
}

// SNTRUP1013 returns the Streamlined NTRU Prime 1013 parameter set (p=1013, q=7177, w=448).
func SNTRUP1013() Parameters {
	return Parameters{
		id: paramID1013, name: "sntrup1013",
		p: 1013, q: 7177, w: 448, q12: 3588,
		rqBytes: 1623, roundedBytes: 1423, smallBytes: 254,
		pkBytes: 1623, ctBytes: 1455, skBytes: 2417,
	}
}

// SNTRUP1277 returns the Streamlined NTRU Prime 1277 parameter set (p=1277, q=7879, w=492).
func SNTRUP1277() Parameters {
	return Parameters{
		id: paramID1277, name: "sntrup1277",
		p: 1277, q: 7879, w: 492, q12: 3939,
		rqBytes: 2067, roundedBytes: 1815, smallBytes: 320,
		pkBytes: 2067, ctBytes: 1847, skBytes: 3059,
	}
}

func (p Parameters) valid() bool {
	return validSNTRUPParamIDCore(p.id)
}

// String returns the canonical parameter set name.
func (p Parameters) String() string {
	if !p.valid() {
		return "sntrup-invalid"
	}
	return p.name
}

// Name returns the canonical parameter set name.
func (p Parameters) Name() string {
	return p.String()
}

// Security returns the security metadata for p, or a zero value for invalid parameters.
func (p Parameters) Security() pqc.Security {
	var cat pqc.Category
	var bits int
	switch p.id {
	case paramID761:
		cat = pqc.Category1
		bits = 128
	case paramID1013:
		cat = pqc.Category3
		bits = 192
	case paramID1277:
		cat = pqc.Category5
		bits = 256
	default:
		return pqc.Security{}
	}
	return pqc.Security{
		Category:      cat,
		IND:           pqc.INDCCA2,
		Reject:        pqc.RejectImplicit,
		ClassicalBits: bits,
		ConstantTime:  true,
		FIPS:          pqc.FIPSNone,
		Status:        pqc.StatusFinal,
		Assumptions:   pqc.AssumptionStructuredLattice,
		Attrs:         pqc.AttrZeroDFR | pqc.AttrHonBindKCT | pqc.AttrHonBindKPK | pqc.AttrMalBindKCT,
	}
}

// PublicKeySize returns the encoded public key size in bytes.
func (p Parameters) PublicKeySize() int { return p.pkBytes }

// SeedSize returns the deterministic seed length in bytes (32), or 0 for invalid parameters.
func (p Parameters) SeedSize() int {
	if !p.valid() {
		return 0
	}
	return SeedSize
}

// ExpandedPrivateKeySize returns the expanded private key size in bytes.
func (p Parameters) ExpandedPrivateKeySize() int { return p.skBytes }

// CiphertextSize returns the ciphertext size in bytes.
func (p Parameters) CiphertextSize() int { return p.ctBytes }

// SharedKeySize returns the shared secret size in bytes (32), or 0 for invalid parameters.
func (p Parameters) SharedKeySize() int {
	if !p.valid() {
		return 0
	}
	return SharedKeySize
}
