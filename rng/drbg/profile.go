package drbg

import (
	"crypto"
	"crypto/aes"
)

// Profile fixes the DRBG mechanism, primitive and security strength.
// Its zero value is not a valid profile.
type Profile uint8

const (
	// Hash profiles use the selected SHA-2 function.
	HashSHA256 Profile = iota + 1
	HashSHA384
	HashSHA512

	// HMAC profiles use the selected SHA-2 function.
	HMACSHA256
	HMACSHA384
	HMACSHA512

	// CTR profiles use AES and the block cipher derivation function.
	CTRAES128
	CTRAES192
	CTRAES256

	// NoDF CTR profiles use fresh entropy directly as seed material.
	CTRAES128NoDF
	CTRAES192NoDF
	CTRAES256NoDF
)

const (
	maxRequestSize = 1 << 16 // bytes, i.e. 2^19 bits
	reseedInterval = 1 << 48 // Generate requests
	maxEntropySize = 48      // AES-256 NoDF: a key and a block
	maxHashSeed    = 111     // SHA-384 and SHA-512: 888 bits
)

// SecurityStrength returns the profile's security strength in bits, or zero
// for an invalid profile. All Hash and HMAC profiles use 256-bit strength.
func (p Profile) SecurityStrength() int {
	switch p {
	case CTRAES128, CTRAES128NoDF:
		return 128
	case CTRAES192, CTRAES192NoDF:
		return 192
	case HashSHA256, HashSHA384, HashSHA512, HMACSHA256, HMACSHA384, HMACSHA512, CTRAES256, CTRAES256NoDF:
		return 256
	default:
		return 0
	}
}

// MaxRequestSize returns the maximum GenerateRandom request size in bytes, or
// zero for an invalid profile.
func (p Profile) MaxRequestSize() int {
	if p.SecurityStrength() == 0 {
		return 0
	}
	return maxRequestSize
}

// ReseedInterval returns the maximum number of GenerateRandom requests before
// a reseed, or zero for an invalid profile.
func (p Profile) ReseedInterval() uint64 {
	if p.SecurityStrength() == 0 {
		return 0
	}
	return reseedInterval
}

func (p Profile) noDF() bool {
	return p >= CTRAES128NoDF && p <= CTRAES256NoDF
}

func (p Profile) seedInputSize() (entropy, nonce int) {
	keySize := p.SecurityStrength() / 8
	if p.noDF() {
		return keySize + aes.BlockSize, 0
	}
	if p == CTRAES192 {
		// The nonce may exceed half the strength. Use the 128-bit length
		// exercised by the CAVS vectors for AES-192 with DF.
		return keySize, 16
	}
	return keySize, keySize / 2
}

func (p Profile) hash() crypto.Hash {
	switch p {
	case HashSHA256, HMACSHA256:
		return crypto.SHA256
	case HashSHA384, HMACSHA384:
		return crypto.SHA384
	default:
		return crypto.SHA512
	}
}

func (p Profile) hashSeedSize() int {
	if p == HashSHA256 {
		return 55 // 440 bits
	}
	return maxHashSeed
}
