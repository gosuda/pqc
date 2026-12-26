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
type AEAD struct {
	id uint16
}

// AES128GCM returns the RFC 9180 AES-128-GCM AEAD (0x0001).
func AES128GCM() AEAD { return AEAD{id: aeadIDAES128GCM} }

// AES256GCM returns the RFC 9180 AES-256-GCM AEAD (0x0002).
func AES256GCM() AEAD { return AEAD{id: aeadIDAES256GCM} }

// ChaCha20Poly1305 returns the RFC 9180 ChaCha20Poly1305 AEAD (0x0003).
func ChaCha20Poly1305() AEAD { return AEAD{id: aeadIDChaCha20Poly1305} }

// ExportOnly returns the RFC 9180 Export-Only AEAD placeholder (0xFFFF).
func ExportOnly() AEAD { return AEAD{id: aeadIDExportOnly} }

// NewAEAD returns the AEAD for id, or ErrUnsupportedSuite if unknown.
func NewAEAD(id uint16) (AEAD, error) {
	a := AEAD{id: id}
	if !a.valid() {
		return AEAD{}, pqc.ErrUnsupportedSuite
	}
	return a, nil
}

func (a AEAD) valid() bool {
	switch a.id {
	case aeadIDAES128GCM, aeadIDAES256GCM, aeadIDChaCha20Poly1305, aeadIDExportOnly:
		return true
	default:
		return false
	}
}

func (a AEAD) isExportOnly() bool { return a.id == aeadIDExportOnly }

// ID returns the 16-bit RFC 9180 AEAD identifier.
func (a AEAD) ID() uint16 { return a.id }

// KeySize returns the AEAD key size in bytes (0 for ExportOnly).
func (a AEAD) KeySize() int {
	switch a.id {
	case aeadIDAES128GCM:
		return 16
	case aeadIDAES256GCM, aeadIDChaCha20Poly1305:
		return 32
	default:
		return 0
	}
}

// NonceSize returns the AEAD nonce size in bytes (0 for ExportOnly).
func (a AEAD) NonceSize() int {
	switch a.id {
	case aeadIDAES128GCM, aeadIDAES256GCM, aeadIDChaCha20Poly1305:
		return 12
	default:
		return 0
	}
}

// Overhead returns the AEAD authentication tag size in bytes (0 for ExportOnly).
func (a AEAD) Overhead() int {
	switch a.id {
	case aeadIDAES128GCM, aeadIDAES256GCM, aeadIDChaCha20Poly1305:
		return 16
	default:
		return 0
	}
}

func (a AEAD) newCipher(key []byte) (cipher.AEAD, error) {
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
