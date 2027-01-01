// Package signadapter adapts borrowed signing keys to Go's standard interfaces.
package signadapter

import (
	"crypto"
	"crypto/rand"
	"io"

	"gosuda.org/pqc/internal/entropy"
)

type operation func(io.Reader, []byte, crypto.SignerOpts) ([]byte, error)

type borrowed struct {
	public        func() crypto.PublicKey
	sign, message operation
}

// New binds the public key and the digest and message operations to the same key.
func New(public func() crypto.PublicKey, sign, message operation) crypto.MessageSigner {
	return borrowed{public: public, sign: sign, message: message}
}

func (b borrowed) Public() crypto.PublicKey { return b.public() }

func (b borrowed) Sign(r io.Reader, digest []byte, opts crypto.SignerOpts) ([]byte, error) {
	if err := entropy.CheckReader(r); err != nil {
		return nil, err
	}
	return b.sign(rand.Reader, digest, opts)
}

func (b borrowed) SignMessage(r io.Reader, msg []byte, opts crypto.SignerOpts) ([]byte, error) {
	if err := entropy.CheckReader(r); err != nil {
		return nil, err
	}
	return b.message(rand.Reader, msg, opts)
}
