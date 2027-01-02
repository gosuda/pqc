// Package mceliece implements ISO/IEC 18033-2:2006/Amd 2:2026 Classic McEliece
// (348864 through 8192128 and their semi-systematic 'f' variants) with caller-owned
// reusable workspaces and 128-bit Freivalds PK/SK verification on expanded loads.
//
// Security model: Classic McEliece is an IND-CCA2 code-based key encapsulation
// mechanism (DFR = 0), not a public-key encryption scheme. Encapsulate only
// encapsulates fresh internal uniform randomness and must never wrap arbitrary user
// bytes. Decapsulation uses implicit rejection on invalid ciphertexts. BSI TR-02102-1
// (2026) recommends serial cascaded hybrid use via gosuda.org/pqc/suites
// rather than standalone Classic McEliece for new deployments.
package mceliece

import "gosuda.org/pqc"

// Parameters identifies an ISO/IEC 18033-2 Classic McEliece parameter set.
type Parameters struct {
	id         uint8
	name       string
	semiSys    bool
	m          int
	q          int
	n          int
	t          int
	mt         int
	k          int
	gfPoly     uint32
	fPoly      [4]uint8 // non-zero exponents of F(y) besides y^t (0 marks unused)
	fPolyConst uint16   // constant term of F(y) in GF(2^m) (2 for z in 348864, 1 otherwise)
	pkRowBytes int
	pkBytes    int
	ctBytes    int
	cbitsBytes int
	skBytes    int
}

const (
	paramID348864   uint8 = 1
	paramID348864f  uint8 = 2
	paramID460896   uint8 = 3
	paramID460896f  uint8 = 4
	paramID6688128  uint8 = 5
	paramID6688128f uint8 = 6
	paramID6960119  uint8 = 7
	paramID6960119f uint8 = 8
	paramID8192128  uint8 = 9
	paramID8192128f uint8 = 10

	// SeedSize is the 32-byte key generation seed delta.
	SeedSize = 32
	// SharedKeySize is the 32-byte shared secret size.
	SharedKeySize = 32
	// EncapsSeedSize is the 32-byte deterministic encapsulation seed for KATs.
	EncapsSeedSize = 32

	maxM       = 13
	maxQ       = 8192
	maxT       = 128
	maxMT      = 1664
	maxCTBytes = 208
	maxNBytes  = 1024
)

// McEliece348864 returns Classic McEliece 348864 (m=12, n=3488, t=64).
func McEliece348864() Parameters { return make348864(paramID348864, "mceliece348864", false) }

// McEliece348864f returns Classic McEliece 348864f (semi-systematic).
func McEliece348864f() Parameters { return make348864(paramID348864f, "mceliece348864f", true) }

// McEliece460896 returns Classic McEliece 460896 (m=13, n=4608, t=96).
func McEliece460896() Parameters { return make460896(paramID460896, "mceliece460896", false) }

// McEliece460896f returns Classic McEliece 460896f (semi-systematic).
func McEliece460896f() Parameters { return make460896(paramID460896f, "mceliece460896f", true) }

// McEliece6688128 returns Classic McEliece 6688128 (m=13, n=6688, t=128).
func McEliece6688128() Parameters { return make6688128(paramID6688128, "mceliece6688128", false) }

// McEliece6688128f returns Classic McEliece 6688128f (semi-systematic).
func McEliece6688128f() Parameters { return make6688128(paramID6688128f, "mceliece6688128f", true) }

// McEliece6960119 returns Classic McEliece 6960119 (m=13, n=6960, t=119).
func McEliece6960119() Parameters { return make6960119(paramID6960119, "mceliece6960119", false) }

// McEliece6960119f returns Classic McEliece 6960119f (semi-systematic).
func McEliece6960119f() Parameters { return make6960119(paramID6960119f, "mceliece6960119f", true) }

// McEliece8192128 returns Classic McEliece 8192128 (m=13, n=8192, t=128).
func McEliece8192128() Parameters { return make8192128(paramID8192128, "mceliece8192128", false) }

// McEliece8192128f returns Classic McEliece 8192128f (semi-systematic).
func McEliece8192128f() Parameters { return make8192128(paramID8192128f, "mceliece8192128f", true) }

func make348864(id uint8, name string, f bool) Parameters {
	return Parameters{
		id: id, name: name, semiSys: f,
		m: 12, q: 4096, n: 3488, t: 64, mt: 768, k: 2720,
		gfPoly: 0x1009, fPoly: [4]uint8{3, 1, 0, 0}, fPolyConst: 2,
		pkRowBytes: 340, pkBytes: 261120, ctBytes: 96, cbitsBytes: 5888, skBytes: 6492,
	}
}

func make460896(id uint8, name string, f bool) Parameters {
	return Parameters{
		id: id, name: name, semiSys: f,
		m: 13, q: 8192, n: 4608, t: 96, mt: 1248, k: 3360,
		gfPoly: 0x201b, fPoly: [4]uint8{10, 9, 6, 0}, fPolyConst: 1,
		pkRowBytes: 420, pkBytes: 524160, ctBytes: 156, cbitsBytes: 12800, skBytes: 13608,
	}
}

func make6688128(id uint8, name string, f bool) Parameters {
	return Parameters{
		id: id, name: name, semiSys: f,
		m: 13, q: 8192, n: 6688, t: 128, mt: 1664, k: 5024,
		gfPoly: 0x201b, fPoly: [4]uint8{7, 2, 1, 0}, fPolyConst: 1,
		pkRowBytes: 628, pkBytes: 1044992, ctBytes: 208, cbitsBytes: 12800, skBytes: 13932,
	}
}

func make6960119(id uint8, name string, f bool) Parameters {
	return Parameters{
		id: id, name: name, semiSys: f,
		m: 13, q: 8192, n: 6960, t: 119, mt: 1547, k: 5413,
		gfPoly: 0x201b, fPoly: [4]uint8{8, 0, 0, 0}, fPolyConst: 1,
		pkRowBytes: 677, pkBytes: 1047319, ctBytes: 194, cbitsBytes: 12800, skBytes: 13948,
	}
}

func make8192128(id uint8, name string, f bool) Parameters {
	return Parameters{
		id: id, name: name, semiSys: f,
		m: 13, q: 8192, n: 8192, t: 128, mt: 1664, k: 6528,
		gfPoly: 0x201b, fPoly: [4]uint8{7, 2, 1, 0}, fPolyConst: 1,
		pkRowBytes: 816, pkBytes: 1357824, ctBytes: 208, cbitsBytes: 12800, skBytes: 14120,
	}
}

func (p Parameters) valid() bool {
	return validMcElieceParamIDCore(p.id)
}

// String returns the canonical parameter set name.
func (p Parameters) String() string {
	if !p.valid() {
		return "mceliece-invalid"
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
	case paramID348864, paramID348864f:
		cat = pqc.Category1
		bits = 128
	case paramID460896, paramID460896f:
		cat = pqc.Category3
		bits = 192
	case paramID6688128, paramID6688128f, paramID6960119, paramID6960119f, paramID8192128, paramID8192128f:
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
		Assumptions:   pqc.AssumptionCode,
		Attrs:         pqc.AttrZeroDFR | pqc.AttrHonBindKCT | pqc.AttrMalBindKCT,
	}
}

// PublicKeySize returns the public key size in bytes.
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

func (p Parameters) rowWordsAligned() int {
	lay, ok := lookupMcElieceParamLayoutCore(p.id)
	if !ok {
		return 0
	}
	return int(lay.RowWords)
}
