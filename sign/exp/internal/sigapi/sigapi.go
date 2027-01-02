// Package sigapi implements the common entropy and adapter conventions for
// experimental signatures that accept messages, not external digests.
package sigapi

import (
	"crypto"
	"crypto/rand"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/entropy"
	"gosuda.org/pqc/rng"
)

// Fill uses provider when specified, otherwise crypto/rand.
func Fill(provider rng.Provider, dst []byte) error {
	if provider != nil {
		return entropy.Fill(provider, dst)
	}
	_, err := rand.Read(dst)
	return err
}

// Context accepts the standard pure-message options and rejects prehashing.
func Context(opts crypto.SignerOpts) (string, error) {
	switch o := opts.(type) {
	case nil:
		return "", nil
	case crypto.Hash:
		if o == 0 {
			return "", nil
		}
	case *pqc.SignOptions:
		return contextFromOptions(o)
	}
	return "", pqc.ErrInvalidInput
}

func contextFromOptions(o *pqc.SignOptions) (string, error) {
	if o == nil {
		return "", nil
	}
	ph, err := o.Validate()
	if err != nil {
		return "", err
	}
	if o.ExternalMu || ph != pqc.PreHashNone || o.Hash != 0 {
		return "", pqc.ErrInvalidInput
	}
	return o.Context, nil
}
