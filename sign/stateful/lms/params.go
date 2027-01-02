package lms

import "gosuda.org/pqc"

// LMSType identifies a supported NIST SP 800-208 / RFC 8554 LMS Merkle tree parameter set.
type LMSType uint32

// LMOTSType identifies a supported NIST SP 800-208 / RFC 8554 LM-OTS one-time signature parameter set.
type LMOTSType uint32

// Supported NIST SP 800-208 / RFC 8554 LMS and LM-OTS type codes.
const (
	LMSSHA256M32H5   LMSType = 5
	LMSSHA256M32H10  LMSType = 6
	LMSSHA256M24H5   LMSType = 10
	LMSSHAKE256M32H5 LMSType = 15

	LMOTSSHA256N32W4   LMOTSType = 3
	LMOTSSHA256N32W8   LMOTSType = 4
	LMOTSSHA256N24W8   LMOTSType = 8
	LMOTSSHAKE256N32W4 LMOTSType = 11
)

// Parameters selects an LMS or HSS parameter set. Use [GenerateKey] for default
// randomness, [Parameters.GenerateKeyWithRNG] for a custom provider, or
// [Parameters.ImportPublicKey] to load an RFC 8554 verification key.
type Parameters struct {
	lmsType  LMSType
	otsType  LMOTSType
	levels   int
	name     string
	m        int
	h        int
	w        int
	p        int
	ls       int
	useSHAKE bool
}

// LMSSHA256M32H5W8 returns a fast SP 800-208 LMS parameter set (32 signatures, SHA-256, m=32, h=5, w=8).
func LMSSHA256M32H5W8() Parameters {
	return Parameters{
		lmsType: LMSSHA256M32H5, otsType: LMOTSSHA256N32W8, levels: 1,
		name: "LMS_SHA256_M32_H5_W8", m: 32, h: 5, w: 8, p: 34, ls: 0,
	}
}

// LMSSHA256M32H10W4 returns SP 800-208 LMS_SHA256_M32_H10 with LMOTS_SHA256_N32_W4 (1024 signatures).
func LMSSHA256M32H10W4() Parameters {
	return Parameters{
		lmsType: LMSSHA256M32H10, otsType: LMOTSSHA256N32W4, levels: 1,
		name: "LMS_SHA256_M32_H10_W4", m: 32, h: 10, w: 4, p: 67, ls: 4,
	}
}

// LMSSHAKE256M32H5W4 returns SP 800-208 SHAKE256 LMS (m=32, h=5, w=4).
func LMSSHAKE256M32H5W4() Parameters {
	return Parameters{
		lmsType: LMSSHAKE256M32H5, otsType: LMOTSSHAKE256N32W4, levels: 1,
		name: "LMS_SHAKE_M32_H5_W4", m: 32, h: 5, w: 4, p: 67, ls: 4, useSHAKE: true,
	}
}

// LMSSHA256M24H5W8 returns SP 800-208 LMS_SHA256_M24_H5 with LMOTS_SHA256_N24_W8.
func LMSSHA256M24H5W8() Parameters {
	return Parameters{
		lmsType: LMSSHA256M24H5, otsType: LMOTSSHA256N24W8, levels: 1,
		name: "LMS_SHA256_M24_H5_W8", m: 24, h: 5, w: 8, p: 26, ls: 0,
	}
}

// HSS2LevelSHA256M32H5W8 returns a 2-level HSS hierarchy (32 * 32 = 1024 signatures).
func HSS2LevelSHA256M32H5W8() Parameters {
	return Parameters{
		lmsType: LMSSHA256M32H5, otsType: LMOTSSHA256N32W8, levels: 2,
		name: "HSS_L2_SHA256_M32_H5_W8", m: 32, h: 5, w: 8, p: 34, ls: 0,
	}
}

func (p Parameters) dims() lmsParamDims {
	return lmsParamDims{
		lmsType: uint32(p.lmsType),
		otsType: uint32(p.otsType),
		levels:  int32(p.levels), //nolint:gosec // parameter dimensions validated by validLMSDimsCore
		m:       int32(p.m),      //nolint:gosec // parameter dimensions validated by validLMSDimsCore
		h:       int32(p.h),      //nolint:gosec // parameter dimensions validated by validLMSDimsCore
		w:       int32(p.w),      //nolint:gosec // parameter dimensions validated by validLMSDimsCore
		p:       int32(p.p),      //nolint:gosec // parameter dimensions validated by validLMSDimsCore
		ls:      int32(p.ls),     //nolint:gosec // parameter dimensions validated by validLMSDimsCore
	}
}

func (p Parameters) valid() bool {
	return validLMSDimsCore(p.dims())
}

func (p Parameters) paramID() uint32 {
	return (uint32(p.levels&0xFF) << 24) | (uint32(p.lmsType) << 12) | uint32(p.otsType)
}

func lookupParamsByID(id uint32) (Parameters, bool) {
	all := []Parameters{
		LMSSHA256M32H5W8(),
		LMSSHA256M32H10W4(),
		LMSSHAKE256M32H5W4(),
		LMSSHA256M24H5W8(),
		HSS2LevelSHA256M32H5W8(),
	}
	for _, p := range all {
		if p.paramID() == id {
			return p, true
		}
	}
	return Parameters{}, false
}

// String returns the canonical parameter set name, or "lms-invalid" for zero values.
func (p Parameters) String() string {
	if !p.valid() {
		return "lms-invalid"
	}
	return p.name
}

// MaxSignatures returns the total number of one-time signatures supported by p, or 0 for zero values.
func (p Parameters) MaxSignatures() uint64 {
	if !p.valid() {
		return 0
	}
	totalH := p.h * p.levels
	if totalH >= 64 {
		return ^uint64(0)
	}
	return uint64(1) << uint8(totalH&63)
}

// PublicKeySize returns the RFC 8554 encoded public key size in bytes, or 0 for zero values.
func (p Parameters) PublicKeySize() int {
	pkSize, _, _, _, ok := lmsSizesCore(p.dims())
	if !ok {
		return 0
	}
	return pkSize
}

// SignatureSize returns the RFC 8554 encoded signature size in bytes, or 0 for zero values.
func (p Parameters) SignatureSize() int {
	_, _, _, fullSigSize, ok := lmsSizesCore(p.dims())
	if !ok {
		return 0
	}
	return fullSigSize
}

// Security returns the security metadata for p, or a zero value for invalid parameters.
func (p Parameters) Security() pqc.Security {
	if !p.valid() {
		return pqc.Security{}
	}
	cat := pqc.Category5
	bits := 256
	if p.m == 24 {
		cat = pqc.Category3
		bits = 192
	}
	return pqc.Security{
		Category:      cat,
		IND:           pqc.INDNone,
		Reject:        pqc.RejectExplicit,
		ClassicalBits: bits,
		ConstantTime:  true,
		FIPS:          pqc.FIPSNone,
		Status:        pqc.StatusFinal,
		Assumptions:   pqc.AssumptionHash,
		Attrs:         pqc.AttrEUFCMA | pqc.AttrStateful,
	}
}
