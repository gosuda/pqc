package hqc

// Parameters identifies a NIST 2025 v5.x (FIPS 207 draft) HQC parameter set.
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
	skBytes   int
	lastMask  uint64
	barrettTh uint32
}

const (
	paramID128 uint8 = 1
	paramID192 uint8 = 2
	paramID256 uint8 = 3

	// SeedSize is the 32-byte HQC 2025 v5.x root seed_KEM size.
	SeedSize = 32
	// SaltSize is the 16-byte HQC 2025 v5.x per-encapsulation salt size.
	SaltSize = 16
	// SharedKeySize is the 32-byte shared secret size.
	SharedKeySize = 32
	// EncapsSeedSize is the 48-byte deterministic encapsulation seed (k <= 32B m + 16B salt).
	EncapsSeedSize = 48

	maxN        = 57637
	maxVecBytes = 7205
	maxVecWords = 901
	maxVBytes   = 7200
	maxPKBytes  = 7237
	maxCTBytes  = 14421
	maxSKBytes  = 7237 + 32 + 32 + 32
	maxK        = 32
	maxN1       = 90
	maxDelta    = 29
	maxW        = 149
)

// HQC128Draft2025 returns the NIST 2025 v5.x HQC-128 (HQC-1) parameter set.
// Symbols carry the Draft2025 epoch lock until final FIPS 207 publication.
func HQC128Draft2025() Parameters {
	return Parameters{
		id: paramID128, name: "HQC-128-Draft2025",
		n: 17669, n1: 46, n2: 384, rmMult: 3, k: 16, delta: 15,
		w: 66, wr: 75, we: 75,
		vecBytes: 2209, vecWords: 277, vBytes: 2208,
		pkBytes: 2241, ctBytes: 4433, skBytes: 2241 + 32 + 16 + 32,
		lastMask:  (uint64(1) << (17669 % 64)) - 1,
		barrettTh: (16777216 / 17669) * 17669,
	}
}

// HQC192Draft2025 returns the NIST 2025 v5.x HQC-192 (HQC-3) parameter set.
// Symbols carry the Draft2025 epoch lock until final FIPS 207 publication.
func HQC192Draft2025() Parameters {
	return Parameters{
		id: paramID192, name: "HQC-192-Draft2025",
		n: 35851, n1: 56, n2: 640, rmMult: 5, k: 24, delta: 16,
		w: 100, wr: 114, we: 114,
		vecBytes: 4482, vecWords: 561, vBytes: 4480,
		pkBytes: 4514, ctBytes: 8978, skBytes: 4514 + 32 + 24 + 32,
		lastMask:  (uint64(1) << (35851 % 64)) - 1,
		barrettTh: (16777216 / 35851) * 35851,
	}
}

// HQC256Draft2025 returns the NIST 2025 v5.x HQC-256 (HQC-5) parameter set.
// Symbols carry the Draft2025 epoch lock until final FIPS 207 publication.
func HQC256Draft2025() Parameters {
	return Parameters{
		id: paramID256, name: "HQC-256-Draft2025",
		n: 57637, n1: 90, n2: 640, rmMult: 5, k: 32, delta: 29,
		w: 131, wr: 149, we: 149,
		vecBytes: 7205, vecWords: 901, vBytes: 7200,
		pkBytes: 7237, ctBytes: 14421, skBytes: 7237 + 32 + 32 + 32,
		lastMask:  (uint64(1) << (57637 % 64)) - 1,
		barrettTh: (16777216 / 57637) * 57637,
	}
}

func (p Parameters) valid() bool {
	return p.id == paramID128 || p.id == paramID192 || p.id == paramID256
}

// String returns the canonical parameter set name.
func (p Parameters) String() string { return p.name }

// PublicKeySize returns the public key size in bytes.
func (p Parameters) PublicKeySize() int { return p.pkBytes }

// PrivateKeySize returns the compact seed size in bytes (32).
func (p Parameters) PrivateKeySize() int { return SeedSize }

// ExpandedPrivateKeySize returns the expanded private key size in bytes.
func (p Parameters) ExpandedPrivateKeySize() int { return p.skBytes }

// CiphertextSize returns the ciphertext size in bytes.
func (p Parameters) CiphertextSize() int { return p.ctBytes }

// SharedKeySize returns the shared secret size in bytes (32).
func (p Parameters) SharedKeySize() int { return SharedKeySize }
