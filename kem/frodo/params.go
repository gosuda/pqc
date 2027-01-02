package frodo

import "gosuda.org/pqc"

// Parameters identifies an ISO/IEC 18033-2:2006/Amd 2:2026 FrodoKEM parameter set.
type Parameters struct {
	id          uint8
	name        string
	useAES      bool
	useSHAKE256 bool
	n           int
	dBits       int
	qMask       uint16
	extBits     int // B
	lenS        int
	lenSeedSE   int
	lenZ        int
	lenMu       int
	lenSalt     int
	lenPKH      int
	lenSS       int
	c1Bytes     int
	c2Bytes     int
	pkBytes     int
	ctBytes     int
	skBytes     int
	seedBytes   int
}

const (
	paramID640AES    uint8 = 1
	paramID640SHAKE  uint8 = 2
	paramID976AES    uint8 = 3
	paramID976SHAKE  uint8 = 4
	paramID1344AES   uint8 = 5
	paramID1344SHAKE uint8 = 6

	nBar       = 8
	lenSeedA   = 16
	maxN       = 1344
	maxPKBytes = 21520
	maxCTBytes = 21696
	maxSKBytes = 43088
	maxMu      = 32
	maxSalt    = 64
	maxSeedSE  = 64
)

var (
	cdf640  = [13]uint16{4643, 13363, 20579, 25843, 29227, 31145, 32103, 32525, 32689, 32745, 32762, 32766, 32767}
	cdf976  = [11]uint16{5638, 15915, 23689, 28571, 31116, 32217, 32613, 32731, 32760, 32766, 32767}
	cdf1344 = [7]uint16{9142, 23462, 30338, 32361, 32725, 32765, 32767}
)

// FrodoKEM640AES returns ISO/IEC 18033-2 FrodoKEM-640-AES.
func FrodoKEM640AES() Parameters { return make640(paramID640AES, "FrodoKEM-640-AES", true) }

// FrodoKEM640SHAKE returns ISO/IEC 18033-2 FrodoKEM-640-SHAKE.
func FrodoKEM640SHAKE() Parameters { return make640(paramID640SHAKE, "FrodoKEM-640-SHAKE", false) }

// FrodoKEM976AES returns ISO/IEC 18033-2 FrodoKEM-976-AES.
func FrodoKEM976AES() Parameters { return make976(paramID976AES, "FrodoKEM-976-AES", true) }

// FrodoKEM976SHAKE returns ISO/IEC 18033-2 FrodoKEM-976-SHAKE.
func FrodoKEM976SHAKE() Parameters { return make976(paramID976SHAKE, "FrodoKEM-976-SHAKE", false) }

// FrodoKEM1344AES returns ISO/IEC 18033-2 FrodoKEM-1344-AES.
func FrodoKEM1344AES() Parameters { return make1344(paramID1344AES, "FrodoKEM-1344-AES", true) }

// FrodoKEM1344SHAKE returns ISO/IEC 18033-2 FrodoKEM-1344-SHAKE.
func FrodoKEM1344SHAKE() Parameters { return make1344(paramID1344SHAKE, "FrodoKEM-1344-SHAKE", false) }

func make640(id uint8, name string, useAES bool) Parameters {
	return Parameters{
		id: id, name: name, useAES: useAES, useSHAKE256: false,
		n: 640, dBits: 15, qMask: 0x7FFF, extBits: 2,
		lenS: 16, lenSeedSE: 32, lenZ: 16, lenMu: 16, lenSalt: 32, lenPKH: 16, lenSS: 16,
		c1Bytes: 9600, c2Bytes: 120,
		pkBytes: 9616, ctBytes: 9752, skBytes: 19888, seedBytes: 64,
	}
}

func make976(id uint8, name string, useAES bool) Parameters {
	return Parameters{
		id: id, name: name, useAES: useAES, useSHAKE256: true,
		n: 976, dBits: 16, qMask: 0xFFFF, extBits: 3,
		lenS: 24, lenSeedSE: 48, lenZ: 16, lenMu: 24, lenSalt: 48, lenPKH: 24, lenSS: 24,
		c1Bytes: 15616, c2Bytes: 128,
		pkBytes: 15632, ctBytes: 15792, skBytes: 31296, seedBytes: 88,
	}
}

func make1344(id uint8, name string, useAES bool) Parameters {
	return Parameters{
		id: id, name: name, useAES: useAES, useSHAKE256: true,
		n: 1344, dBits: 16, qMask: 0xFFFF, extBits: 4,
		lenS: 32, lenSeedSE: 64, lenZ: 16, lenMu: 32, lenSalt: 64, lenPKH: 32, lenSS: 32,
		c1Bytes: 21504, c2Bytes: 128,
		pkBytes: 21520, ctBytes: 21696, skBytes: 43088, seedBytes: 112,
	}
}

func (p Parameters) valid() bool {
	return validFrodoParamIDCore(p.id)
}

func (p Parameters) cdf() (tbl [13]uint16, n int) {
	switch p.n {
	case 640:
		return cdf640, len(cdf640)
	case 976:
		copy(tbl[:], cdf976[:])
		return tbl, len(cdf976)
	default:
		copy(tbl[:], cdf1344[:])
		return tbl, len(cdf1344)
	}
}

// String returns the canonical FrodoKEM parameter set name.
func (p Parameters) String() string {
	if !p.valid() {
		return "frodokem-invalid"
	}
	return p.name
}

// Name returns the canonical FrodoKEM parameter set name.
func (p Parameters) Name() string {
	return p.String()
}

// Security returns the security metadata for p, or a zero value for invalid parameters.
func (p Parameters) Security() pqc.Security {
	var cat pqc.Category
	var bits int
	switch p.id {
	case paramID640AES, paramID640SHAKE:
		cat = pqc.Category1
		bits = 128
	case paramID976AES, paramID976SHAKE:
		cat = pqc.Category3
		bits = 192
	case paramID1344AES, paramID1344SHAKE:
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
		Assumptions:   pqc.AssumptionUnstructuredLattice,
		Attrs:         pqc.AttrHonBindKCT | pqc.AttrHonBindKPK | pqc.AttrMalBindKCT,
	}
}

// PublicKeySize returns the encoded public key size in bytes.
func (p Parameters) PublicKeySize() int { return p.pkBytes }

// ExpandedPrivateKeySize returns the expanded private key size in bytes.
func (p Parameters) ExpandedPrivateKeySize() int { return p.skBytes }

// SeedSize returns the deterministic keygen seed size (s || seedSE || z) in bytes.
func (p Parameters) SeedSize() int { return p.seedBytes }

// EncapsSeedSize returns the deterministic encapsulation seed size (mu || salt) in bytes.
func (p Parameters) EncapsSeedSize() int { return p.lenMu + p.lenSalt }

// CiphertextSize returns the ISO salted ciphertext size in bytes.
func (p Parameters) CiphertextSize() int { return p.ctBytes }

// SharedKeySize returns the shared secret size in bytes (16, 24, or 32).
func (p Parameters) SharedKeySize() int { return p.lenSS }
