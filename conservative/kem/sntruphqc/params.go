// Package sntruphqc implements the flagship conservative 3-way hybrid KEM combining
// Streamlined NTRU Prime (non-cyclotomic lattice), HQC (quasi-cyclic code, NIST 2025 v5.x),
// and X448 (224-bit Goldilocks ECDH) via the Universal Kitchen-Sink Combiner.
package sntruphqc

import (
	"gosuda.org/pqc/conservative/internal/x448"
	"gosuda.org/pqc/conservative/kem/hqc"
	"gosuda.org/pqc/conservative/kem/sntrup"
)

// Parameters identifies a conservative 3-way sntrup+HQC+X448 hybrid profile.
type Parameters struct {
	id      uint8
	name    string
	label   string
	sntrupP sntrup.Parameters
	hqcP    hqc.Parameters
	pkBytes int
	ctBytes int
}

const (
	paramID761HQC192  uint8 = 1
	paramID1013HQC256 uint8 = 2
	paramID1277HQC256 uint8 = 3

	// SeedSize is the 32-byte master root seed size.
	SeedSize = 32
	// SharedKeySize is the 32-byte combined shared secret size.
	SharedKeySize = 32
	// EncapsSeedSize is the deterministic encapsulation seed size (32B sntrup + 48B HQC + 56B X448 = 136B).
	EncapsSeedSize = sntrup.EncapsSeedSize + hqc.EncapsSeedSize + x448.Size

	maxPKBytes = 2067 + 7237 + x448.Size
	maxCTBytes = 1847 + 14421 + x448.Size
)

// SNTRUP761HQC192Draft2025X448 returns the balanced conservative 3-way hybrid
// (sntrup761 + HQC-192-Draft2025 + X448: PK 5,728 B, CT 10,073 B).
func SNTRUP761HQC192Draft2025X448() Parameters {
	sp := sntrup.SNTRUP761()
	hp := hqc.HQC192Draft2025()
	return Parameters{
		id:      paramID761HQC192,
		name:    "sntrup761+HQC-192-Draft2025+X448",
		label:   "gosuda.pqc.kem.sntrup761-hqc192draft2025-x448.v1",
		sntrupP: sp,
		hqcP:    hp,
		pkBytes: sp.PublicKeySize() + hp.PublicKeySize() + x448.Size,
		ctBytes: sp.CiphertextSize() + hp.CiphertextSize() + x448.Size,
	}
}

// SNTRUP1013HQC256Draft2025X448 returns the high conservative 3-way hybrid
// (sntrup1013 + HQC-256-Draft2025 + X448: PK 8,916 B, CT 15,932 B).
func SNTRUP1013HQC256Draft2025X448() Parameters {
	sp := sntrup.SNTRUP1013()
	hp := hqc.HQC256Draft2025()
	return Parameters{
		id:      paramID1013HQC256,
		name:    "sntrup1013+HQC-256-Draft2025+X448",
		label:   "gosuda.pqc.kem.sntrup1013-hqc256draft2025-x448.v1",
		sntrupP: sp,
		hqcP:    hp,
		pkBytes: sp.PublicKeySize() + hp.PublicKeySize() + x448.Size,
		ctBytes: sp.CiphertextSize() + hp.CiphertextSize() + x448.Size,
	}
}

// SNTRUP1277HQC256Draft2025X448 returns the maximum conservative 3-way hybrid
// (sntrup1277 + HQC-256-Draft2025 + X448: PK 9,360 B, CT 16,324 B).
func SNTRUP1277HQC256Draft2025X448() Parameters {
	sp := sntrup.SNTRUP1277()
	hp := hqc.HQC256Draft2025()
	return Parameters{
		id:      paramID1277HQC256,
		name:    "sntrup1277+HQC-256-Draft2025+X448",
		label:   "gosuda.pqc.kem.sntrup1277-hqc256draft2025-x448.v1",
		sntrupP: sp,
		hqcP:    hp,
		pkBytes: sp.PublicKeySize() + hp.PublicKeySize() + x448.Size,
		ctBytes: sp.CiphertextSize() + hp.CiphertextSize() + x448.Size,
	}
}

func (p Parameters) valid() bool {
	return p.id == paramID761HQC192 || p.id == paramID1013HQC256 || p.id == paramID1277HQC256
}

// String returns the canonical profile name.
func (p Parameters) String() string { return p.name }

// Label returns the normative domain-separation combiner label.
func (p Parameters) Label() string { return p.label }

// PublicKeySize returns the combined public key size in bytes.
func (p Parameters) PublicKeySize() int { return p.pkBytes }

// PrivateKeySize returns the compact master root seed size in bytes (32).
func (p Parameters) PrivateKeySize() int { return SeedSize }

// CiphertextSize returns the combined ciphertext size in bytes.
func (p Parameters) CiphertextSize() int { return p.ctBytes }

// SharedKeySize returns the combined shared secret size in bytes (32).
func (p Parameters) SharedKeySize() int { return SharedKeySize }
