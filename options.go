package pqc

import "crypto"

// MaxContextLength is the maximum byte length of a FIPS 204/205 domain separation context string.
const MaxContextLength = 255

// PreHash identifies a FIPS 204/205 pre-hash function, including XOFs absent from crypto.Hash.
type PreHash uint8

// Supported FIPS 204/205 pre-hash algorithms.
const (
	PreHashNone PreHash = iota
	PreHashSHA224
	PreHashSHA256
	PreHashSHA384
	PreHashSHA512
	PreHashSHA512_224
	PreHashSHA512_256
	PreHashSHA3_224
	PreHashSHA3_256
	PreHashSHA3_384
	PreHashSHA3_512
	PreHashSHAKE128
	PreHashSHAKE256
)

type cryptoHashEntry struct {
	h  crypto.Hash
	ph PreHash
}

var cryptoHashMap = [10]cryptoHashEntry{
	{crypto.SHA224, PreHashSHA224},
	{crypto.SHA256, PreHashSHA256},
	{crypto.SHA384, PreHashSHA384},
	{crypto.SHA512, PreHashSHA512},
	{crypto.SHA512_224, PreHashSHA512_224},
	{crypto.SHA512_256, PreHashSHA512_256},
	{crypto.SHA3_224, PreHashSHA3_224},
	{crypto.SHA3_256, PreHashSHA3_256},
	{crypto.SHA3_384, PreHashSHA3_384},
	{crypto.SHA3_512, PreHashSHA3_512},
}

// DigestSize returns the normative digest or XOF output length in bytes for p, or 0 for PreHashNone or unknown values.
func (p PreHash) DigestSize() int {
	switch p {
	case PreHashSHA224, PreHashSHA512_224, PreHashSHA3_224:
		return 28
	case PreHashSHA256, PreHashSHA512_256, PreHashSHA3_256, PreHashSHAKE128:
		return 32
	case PreHashSHA384, PreHashSHA3_384:
		return 48
	case PreHashSHA512, PreHashSHA3_512, PreHashSHAKE256:
		return 64
	default:
		return 0
	}
}

// PreHashFromCryptoHash converts a standard crypto.Hash to PreHash.
func PreHashFromCryptoHash(h crypto.Hash) (PreHash, error) {
	if h == crypto.Hash(0) {
		return PreHashNone, nil
	}
	for i := range cryptoHashMap {
		if cryptoHashMap[i].h == h {
			return cryptoHashMap[i].ph, nil
		}
	}
	return PreHashNone, ErrUnsupportedHash
}

// SignOptions configures FIPS 204/205 context strings, pre-hash mode, and external mu mode.
type SignOptions struct {
	Context    string
	Hash       crypto.Hash
	PreHash    PreHash
	ExternalMu bool
}

// HashFunc implements crypto.SignerOpts.
func (o *SignOptions) HashFunc() crypto.Hash {
	if o == nil {
		return 0
	}
	return o.Hash
}

// Validate checks internal consistency of SignOptions and returns the resolved PreHash.
func (o *SignOptions) Validate() (PreHash, error) {
	if o == nil {
		return PreHashNone, nil
	}
	if len(o.Context) > MaxContextLength {
		return PreHashNone, ErrContextTooLong
	}
	if o.ExternalMu || isStdExternalMuHash(o.Hash) {
		return validateExternalMu(o)
	}
	return resolvePreHash(o.Hash, o.PreHash)
}

func validateExternalMu(o *SignOptions) (PreHash, error) {
	if (o.Hash != 0 && !isStdExternalMuHash(o.Hash)) || o.PreHash != PreHashNone || o.Context != "" {
		return PreHashNone, ErrInvalidInput
	}
	return PreHashNone, nil
}

func resolvePreHash(h crypto.Hash, ph PreHash) (PreHash, error) {
	if h != 0 && ph != PreHashNone {
		return PreHashNone, ErrInvalidInput
	}
	if h != 0 {
		return PreHashFromCryptoHash(h)
	}
	if ph != PreHashNone && ph.DigestSize() == 0 {
		return PreHashNone, ErrUnsupportedHash
	}
	return ph, nil
}
