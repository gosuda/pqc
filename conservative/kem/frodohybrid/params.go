// Package frodohybrid implements ISO-frozen conservative hybrid KEMs combining
// FrodoKEM (unstructured LWE) with X25519/X448 and optionally Streamlined NTRU Prime
// via the Universal Kitchen-Sink Combiner.
package frodohybrid

import (
	"encoding/binary"

	"gosuda.org/pqc/conservative/internal/keccak"
	"gosuda.org/pqc/conservative/internal/x448"
	"gosuda.org/pqc/conservative/kem/frodo"
	"gosuda.org/pqc/conservative/kem/sntrup"
)

// Parameters identifies a FrodoKEM conservative hybrid profile.
type Parameters struct {
	id        uint8
	name      string
	label     string
	hasSNTRUP bool
	useX25519 bool
	sntrupP   sntrup.Parameters
	frodoP    frodo.Parameters
	ecSize    int
	pkBytes   int
	ctBytes   int
}

const (
	paramIDFrodo640X25519    uint8 = 1
	paramIDFrodo976X448      uint8 = 2
	paramIDFrodo1344X448     uint8 = 3
	paramIDSNTRUP761Frodo976 uint8 = 4

	// SeedSize is the 32-byte master root seed size.
	SeedSize = 32
	// SharedKeySize is the 32-byte combined shared secret size.
	SharedKeySize = 32

	pkHashDomain = "gosuda.pqc.pkhash.v1"
	combDomain   = "gosuda.pqc.comb.v1"
	skgenDomain  = "gosuda.pqc.skgen.v1"
	x25RejDomain = "gosuda.pqc.x25519.reject.v1"

	maxPKBytes = 21520 + x448.Size
	maxCTBytes = 21696 + x448.Size
)

// Frodo640SHAKEX25519 returns the L1 ISO hybrid FrodoKEM-640-SHAKE + X25519.
func Frodo640SHAKEX25519() Parameters {
	fp := frodo.FrodoKEM640SHAKE()
	return Parameters{
		id: paramIDFrodo640X25519, name: "FrodoKEM-640-SHAKE+X25519",
		label:     "gosuda.pqc.kem.frodo640shake-x25519.v1",
		useX25519: true, frodoP: fp, ecSize: 32,
		pkBytes: fp.PublicKeySize() + 32,
		ctBytes: fp.CiphertextSize() + 32,
	}
}

// Frodo976SHAKEX448 returns the L3 ISO-frozen conservative twin FrodoKEM-976-SHAKE + X448
// (PK 15,688 B, CT 15,848 B).
func Frodo976SHAKEX448() Parameters {
	fp := frodo.FrodoKEM976SHAKE()
	return Parameters{
		id: paramIDFrodo976X448, name: "FrodoKEM-976-SHAKE+X448",
		label:  "gosuda.pqc.kem.frodo976shake-x448.v1",
		frodoP: fp, ecSize: x448.Size,
		pkBytes: fp.PublicKeySize() + x448.Size,
		ctBytes: fp.CiphertextSize() + x448.Size,
	}
}

// Frodo1344SHAKEX448 returns the L5 ISO hybrid FrodoKEM-1344-SHAKE + X448.
func Frodo1344SHAKEX448() Parameters {
	fp := frodo.FrodoKEM1344SHAKE()
	return Parameters{
		id: paramIDFrodo1344X448, name: "FrodoKEM-1344-SHAKE+X448",
		label:  "gosuda.pqc.kem.frodo1344shake-x448.v1",
		frodoP: fp, ecSize: x448.Size,
		pkBytes: fp.PublicKeySize() + x448.Size,
		ctBytes: fp.CiphertextSize() + x448.Size,
	}
}

// SNTRUP761Frodo976SHAKEX448 returns the ISO-frozen 3-way twin sntrup761 + FrodoKEM-976-SHAKE + X448
// (PK 16,846 B, CT 16,887 B).
func SNTRUP761Frodo976SHAKEX448() Parameters {
	sp := sntrup.SNTRUP761()
	fp := frodo.FrodoKEM976SHAKE()
	return Parameters{
		id: paramIDSNTRUP761Frodo976, name: "sntrup761+FrodoKEM-976-SHAKE+X448",
		label:     "gosuda.pqc.kem.sntrup761-frodo976shake-x448.v1",
		hasSNTRUP: true, sntrupP: sp, frodoP: fp, ecSize: x448.Size,
		pkBytes: sp.PublicKeySize() + fp.PublicKeySize() + x448.Size,
		ctBytes: sp.CiphertextSize() + fp.CiphertextSize() + x448.Size,
	}
}

func (p Parameters) valid() bool {
	return p.id >= paramIDFrodo640X25519 && p.id <= paramIDSNTRUP761Frodo976
}

// String returns the canonical profile name.
func (p Parameters) String() string { return p.name }

// PublicKeySize returns the combined public key size in bytes.
func (p Parameters) PublicKeySize() int { return p.pkBytes }

// PrivateKeySize returns the compact 32-byte master root seed size.
func (p Parameters) PrivateKeySize() int { return SeedSize }

// CiphertextSize returns the combined ciphertext size in bytes.
func (p Parameters) CiphertextSize() int { return p.ctBytes }

// SharedKeySize returns the combined shared secret size in bytes (32).
func (p Parameters) SharedKeySize() int { return SharedKeySize }

// EncapsSeedSize returns the deterministic encapsulation seed size for KATs.
func (p Parameters) EncapsSeedSize() int {
	n := p.frodoP.EncapsSeedSize() + p.ecSize
	if p.hasSNTRUP {
		n += sntrup.EncapsSeedSize
	}
	return n
}

func (p Parameters) frodoSlot() byte {
	if p.hasSNTRUP {
		return 0x02
	}
	return 0x01
}

func writeLP16(s *keccak.Sponge, label string) {
	var lp [2]byte
	binary.BigEndian.PutUint16(lp[:], uint16(len(label)&0xFFFF))
	s.Write(lp[:])
	s.Write([]byte(label))
}

func computePKHash(out *[64]byte, slot byte, label string, pkBytes []byte) {
	h := keccak.NewSHA3512()
	h.Write([]byte(pkHashDomain))
	var b [1]byte
	b[0] = slot
	h.Write(b[:])
	writeLP16(&h, label)
	h.Write(pkBytes)
	h.Read(out[:])
	h.Zeroize()
}

type hybridCombineArgs struct {
	p       Parameters
	ssSnt   []byte
	ssFrodo []byte
	ssEC    []byte
	ctSnt   []byte
	ctFrodo []byte
	ctEC    []byte
	pkHash1 *[64]byte
	pkHash2 *[64]byte
	pkEC    []byte
}

func combineHybrid(out *[SharedKeySize]byte, in hybridCombineArgs) {
	xof := keccak.NewSHAKE256()
	xof.Write([]byte(combDomain))
	writeLP16(&xof, in.p.label)
	if in.p.hasSNTRUP {
		xof.Write(in.ssSnt)
	}
	xof.Write(in.ssFrodo)
	xof.Write(in.ssEC)
	if in.p.hasSNTRUP {
		xof.Write(in.ctSnt)
	}
	xof.Write(in.ctFrodo)
	xof.Write(in.ctEC)
	if in.p.hasSNTRUP {
		xof.Write(in.pkHash1[:])
	}
	xof.Write(in.pkHash2[:])
	xof.Write(in.pkEC)
	xof.Read(out[:])
	xof.Zeroize()
}
