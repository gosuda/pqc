package lms

// LMSType identifies a NIST SP 800-208 / RFC 8554 LMS Merkle tree parameter set.
type LMSType uint32

// LMOTSType identifies a NIST SP 800-208 / RFC 8554 LM-OTS one-time signature parameter set.
type LMOTSType uint32

const (
	LMSSHA256M32H5    LMSType = 5
	LMSSHA256M32H10   LMSType = 6
	LMSSHA256M32H15   LMSType = 7
	LMSSHA256M32H20   LMSType = 8
	LMSSHA256M32H25   LMSType = 9
	LMSSHA256M24H5    LMSType = 10
	LMSSHA256M24H10   LMSType = 11
	LMSSHAKE256M32H5  LMSType = 15
	LMSSHAKE256M32H10 LMSType = 16
	LMSSHAKE256M24H5  LMSType = 20
	LMSSHAKE256M24H10 LMSType = 21

	LMOTSSHA256N32W1   LMOTSType = 1
	LMOTSSHA256N32W2   LMOTSType = 2
	LMOTSSHA256N32W4   LMOTSType = 3
	LMOTSSHA256N32W8   LMOTSType = 4
	LMOTSSHA256N24W1   LMOTSType = 5
	LMOTSSHA256N24W2   LMOTSType = 6
	LMOTSSHA256N24W4   LMOTSType = 7
	LMOTSSHA256N24W8   LMOTSType = 8
	LMOTSSHAKE256N32W1 LMOTSType = 9
	LMOTSSHAKE256N32W2 LMOTSType = 10
	LMOTSSHAKE256N32W4 LMOTSType = 11
	LMOTSSHAKE256N32W8 LMOTSType = 12
	LMOTSSHAKE256N24W1 LMOTSType = 13
	LMOTSSHAKE256N24W2 LMOTSType = 14
	LMOTSSHAKE256N24W4 LMOTSType = 15
	LMOTSSHAKE256N24W8 LMOTSType = 16
)

// Parameters configures an LMS (Levels == 1) or HSS (1 <= Levels <= 8) stateful signer.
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

// LMS_SHA256_M32_H5_W8 returns a fast SP 800-208 LMS parameter set (32 signatures, SHA-256, m=32, h=5, w=8).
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

func (p Parameters) valid() bool {
	return p.m > 0 && p.h > 0 && p.w > 0 && p.p > 0 && p.levels >= 1 && p.levels <= 8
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

// String returns the canonical parameter set name.
func (p Parameters) String() string { return p.name }

// MaxSignatures returns the total number of one-time signatures supported by p.
func (p Parameters) MaxSignatures() uint64 {
	totalH := p.h * p.levels
	if totalH >= 64 {
		return ^uint64(0)
	}
	return uint64(1) << uint8(totalH&63)
}

// PublicKeySize returns the RFC 8554 encoded public key size in bytes.
func (p Parameters) PublicKeySize() int {
	if p.levels > 1 {
		return 4 + 24 + p.m
	}
	return 24 + p.m
}

// SignatureSize returns the RFC 8554 encoded signature size in bytes.
func (p Parameters) SignatureSize() int {
	singleSig := 4 + (4 + p.m + p.p*p.m) + 4 + p.h*p.m
	if p.levels == 1 {
		return singleSig
	}
	singlePK := 24 + p.m
	return 4 + (p.levels-1)*(singleSig+singlePK) + singleSig
}
