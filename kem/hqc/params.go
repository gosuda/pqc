package hqc

import "gosuda.org/pqc"

// Parameters identifies an HQC v5.1 (2026/11/09, pre-FIPS 207) parameter set.
type Parameters struct {
	id        uint8
	name      string
	n         int
	n1        int
	n2        int
	rmMult    int
	k         int
	delta     int
	w         int
	wr        int
	we        int
	vecBytes  int
	vecWords  int
	vBytes    int
	pkBytes   int
	ctBytes   int
	lastMask  uint64
	barrettTh uint32
}

const (
	paramID1 uint8 = 1
	paramID3 uint8 = 2
	paramID5 uint8 = 3

	// SeedSize is the 32-byte HQC v5.1 root seed_KEM (dk_KEM) size.
	SeedSize = 32
	// SaltSize is the 16-byte HQC v5.1 per-encapsulation salt size.
	SaltSize = 16
	// SharedKeySize is the 32-byte shared secret size.
	SharedKeySize = 32
	// EncapsSeedSize is the maximum deterministic encapsulation seed size (kBytes <= 32 + 16B salt).
	EncapsSeedSize = 48

	maxN        = 57637
	maxVecBytes = 7205
	maxVecWords = 901
	maxVBytes   = 7200
	maxPKBytes  = 7237
	maxCTBytes  = 14421
	maxK        = 32
	maxN1       = 90
	maxDelta    = 29
	maxW        = 150
)

// HQC1 returns the HQC v5.1 NIST Security Level 1 parameter set (HQC-1).
func HQC1() Parameters {
	return Parameters{
		id: paramID1, name: "HQC-1",
		n: 17669, n1: 46, n2: 384, rmMult: 3, k: 16, delta: 15,
		w: 67, wr: 76, we: 76,
		vecBytes: 2209, vecWords: 277, vBytes: 2208,
		pkBytes: 2241, ctBytes: 4433,
		lastMask:  (uint64(1) << (17669 % 64)) - 1,
		barrettTh: (16777216 / 17669) * 17669,
	}
}

// HQC3 returns the HQC v5.1 NIST Security Level 3 parameter set (HQC-3).
func HQC3() Parameters {
	return Parameters{
		id: paramID3, name: "HQC-3",
		n: 35851, n1: 56, n2: 640, rmMult: 5, k: 24, delta: 16,
		w: 101, wr: 114, we: 114,
		vecBytes: 4482, vecWords: 561, vBytes: 4480,
		pkBytes: 4514, ctBytes: 8978,
		lastMask:  (uint64(1) << (35851 % 64)) - 1,
		barrettTh: (16777216 / 35851) * 35851,
	}
}

// HQC5 returns the HQC v5.1 NIST Security Level 5 parameter set (HQC-5).
func HQC5() Parameters {
	return Parameters{
		id: paramID5, name: "HQC-5",
		n: 57637, n1: 90, n2: 640, rmMult: 5, k: 32, delta: 29,
		w: 132, wr: 150, we: 150,
		vecBytes: 7205, vecWords: 901, vBytes: 7200,
		pkBytes: 7237, ctBytes: 14421,
		lastMask:  (uint64(1) << (57637 % 64)) - 1,
		barrettTh: (16777216 / 57637) * 57637,
	}
}

func (p Parameters) valid() bool {
	return validHQCParamIDCore(p.id)
}

// String returns the canonical HQC v5.1 parameter set name, or "hqc-invalid" for zero values.
func (p Parameters) String() string {
	if !p.valid() {
		return "hqc-invalid"
	}
	return p.name
}

// Name returns the canonical HQC v5.1 parameter set name.
func (p Parameters) Name() string {
	return p.String()
}

// SeedSize returns the 32-byte seed_KEM length in bytes, or 0 for zero values.
func (p Parameters) SeedSize() int {
	if !p.valid() {
		return 0
	}
	return SeedSize
}

// Security returns the security metadata for p, or a zero value for invalid parameters.
func (p Parameters) Security() pqc.Security {
	var cat pqc.Category
	var bits int
	switch p.id {
	case paramID1:
		cat = pqc.Category1
		bits = 128
	case paramID3:
		cat = pqc.Category3
		bits = 192
	case paramID5:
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
		Status:        pqc.StatusProvisional,
		Assumptions:   pqc.AssumptionCode,
		Attrs:         pqc.AttrHonBindKCT | pqc.AttrHonBindKPK,
	}
}

// PublicKeySize returns the encapsulation key size in bytes, or 0 for zero values.
func (p Parameters) PublicKeySize() int {
	if !p.valid() {
		return 0
	}
	return p.pkBytes
}

// PrivateKeySize returns the compact seed_KEM (dk_KEM) size in bytes (32), or 0 for zero values.
func (p Parameters) PrivateKeySize() int {
	if !p.valid() {
		return 0
	}
	return SeedSize
}

// CiphertextSize returns the ciphertext size in bytes, or 0 for zero values.
func (p Parameters) CiphertextSize() int {
	if !p.valid() {
		return 0
	}
	return p.ctBytes
}

// SharedKeySize returns the shared secret size in bytes (32), or 0 for zero values.
func (p Parameters) SharedKeySize() int {
	if !p.valid() {
		return 0
	}
	return SharedKeySize
}
