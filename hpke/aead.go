package hpke

import (
	"crypto/aes"
	"crypto/cipher"

	"golang.org/x/crypto/chacha20poly1305"

	"gosuda.org/pqc"
)

const (
	aeadIDAES128GCM        uint16 = 0x0001
	aeadIDAES256GCM        uint16 = 0x0002
	aeadIDChaCha20Poly1305 uint16 = 0x0003
	aeadIDExportOnly       uint16 = 0xFFFF
)

// AEAD identifies a standard RFC 9180 HPKE AEAD algorithm (no proprietary AEAD IDs).
type AEAD interface {
	ID() uint16
	KeySize() int
	NonceSize() int
	Overhead() int
	hpkeAEAD() aeadAlgorithm
}

type aeadAlgorithm struct {
	id uint16
}

// AES128GCM returns the RFC 9180 AES-128-GCM AEAD (0x0001).
func AES128GCM() AEAD { return aeadAlgorithm{id: aeadIDAES128GCM} }

// AES256GCM returns the RFC 9180 AES-256-GCM AEAD (0x0002).
func AES256GCM() AEAD { return aeadAlgorithm{id: aeadIDAES256GCM} }

// ChaCha20Poly1305 returns the RFC 9180 ChaCha20Poly1305 AEAD (0x0003).
func ChaCha20Poly1305() AEAD { return aeadAlgorithm{id: aeadIDChaCha20Poly1305} }

// ExportOnly returns the RFC 9180 Export-Only AEAD placeholder (0xFFFF).
func ExportOnly() AEAD { return aeadAlgorithm{id: aeadIDExportOnly} }

// NewAEAD returns the AEAD for id, or ErrUnsupportedSuite if unknown.
func NewAEAD(id uint16) (AEAD, error) {
	a := aeadAlgorithm{id: id}
	if !a.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	return a, nil
}

func (a aeadAlgorithm) hpkeAEAD() aeadAlgorithm { return a }

func (a aeadAlgorithm) valid() bool {
	_, _, _, _, ok := lookupHPKEAEADCore(a.id)
	return ok
}

func (a aeadAlgorithm) isExportOnly() bool {
	_, _, _, exportOnly, ok := lookupHPKEAEADCore(a.id)
	return ok && exportOnly
}

// ID returns the 16-bit RFC 9180 AEAD identifier.
func (a aeadAlgorithm) ID() uint16 { return a.id }

// KeySize returns the AEAD key size in bytes (0 for ExportOnly).
func (a aeadAlgorithm) KeySize() int {
	nk, _, _, _, _ := lookupHPKEAEADCore(a.id)
	return nk
}

// NonceSize returns the AEAD nonce size in bytes (0 for ExportOnly).
func (a aeadAlgorithm) NonceSize() int {
	_, nn, _, _, _ := lookupHPKEAEADCore(a.id)
	return nn
}

// Overhead returns the AEAD authentication tag size in bytes (0 for ExportOnly).
func (a aeadAlgorithm) Overhead() int {
	_, _, overhead, _, _ := lookupHPKEAEADCore(a.id)
	return overhead
}

func (a aeadAlgorithm) fipsMode() pqc.FIPSMode {
	switch a.id {
	case aeadIDAES128GCM, aeadIDAES256GCM, aeadIDExportOnly:
		return pqc.FIPSDelegated
	default:
		return pqc.FIPSNone
	}
}

func (a aeadAlgorithm) newCipher(key []byte) (cipher.AEAD, error) {
	if len(key) != a.KeySize() {
		return nil, pqc.ErrInvalidKey
	}
	switch a.id {
	case aeadIDAES128GCM, aeadIDAES256GCM:
		blk, err := aes.NewCipher(key)
		if err != nil {
			return nil, err
		}
		return cipher.NewGCM(blk)
	case aeadIDChaCha20Poly1305:
		return chacha20poly1305.New(key)
	default:
		return nil, pqc.ErrUnsupportedSuite
	}
}
