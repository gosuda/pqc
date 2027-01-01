package drbg

import (
	"crypto"
	"crypto/sha256"
	"crypto/sha512"
)

// Profile fixes the DRBG mechanism, primitive and security strength.
// Its zero value is not a valid profile.
type Profile uint8

const (
	// HashSHA256 selects Hash_DRBG with SHA-256.
	HashSHA256 Profile = iota + 1
	// HashSHA384 selects Hash_DRBG with SHA-384.
	HashSHA384
	// HashSHA512 selects Hash_DRBG with SHA-512.
	HashSHA512

	// HMACSHA256 selects HMAC_DRBG with SHA-256.
	HMACSHA256
	// HMACSHA384 selects HMAC_DRBG with SHA-384.
	HMACSHA384
	// HMACSHA512 selects HMAC_DRBG with SHA-512.
	HMACSHA512

	// CTRAES128 selects CTR_DRBG with AES-128 and the block cipher derivation function.
	CTRAES128
	// CTRAES192 selects CTR_DRBG with AES-192 and the block cipher derivation function.
	CTRAES192
	// CTRAES256 selects CTR_DRBG with AES-256 and the block cipher derivation function.
	CTRAES256

	// CTRAES128NoDF selects CTR_DRBG with AES-128 and no derivation function.
	CTRAES128NoDF
	// CTRAES192NoDF selects CTR_DRBG with AES-192 and no derivation function.
	CTRAES192NoDF
	// CTRAES256NoDF selects CTR_DRBG with AES-256 and no derivation function.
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

// Initialization includes a nonce except for NoDF. AES-192 with DF uses
// the 128-bit nonce length exercised by the CAVS vectors.
func (p Profile) seedInputSize() (init, reseed int) {
	switch p {
	case CTRAES128:
		return 24, 16
	case CTRAES192:
		return 40, 24
	case CTRAES128NoDF:
		return 32, 32
	case CTRAES192NoDF:
		return 40, 40
	case CTRAES256NoDF:
		return 48, 48
	default:
		return 48, 32
	}
}

type hashAlgorithm crypto.Hash

const (
	sha256Algorithm hashAlgorithm = hashAlgorithm(crypto.SHA256)
	sha384Algorithm hashAlgorithm = hashAlgorithm(crypto.SHA384)
	sha512Algorithm hashAlgorithm = hashAlgorithm(crypto.SHA512)
)

func (p Profile) hash() hashAlgorithm {
	switch p {
	case HashSHA256, HMACSHA256:
		return sha256Algorithm
	case HashSHA384, HMACSHA384:
		return sha384Algorithm
	default:
		return sha512Algorithm
	}
}

func (h hashAlgorithm) size() int {
	if h == sha256Algorithm {
		return sha256.Size
	}
	if h == sha384Algorithm {
		return sha512.Size384
	}
	return sha512.Size
}

func (p Profile) hashSeedSize() uint32 {
	if p == HashSHA256 {
		return 55 // 440 bits
	}
	return maxHashSeed
}
