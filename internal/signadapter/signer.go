// Package signadapter adapts borrowed signing keys to Go's standard interfaces.
package signadapter

import (
	"crypto"
	"crypto/rand"
	"io"

	"gosuda.org/pqc"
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

func (b borrowed) Public() crypto.PublicKey {
	if b.public == nil {
		return nil
	}
	return b.public()
}

func (b borrowed) Sign(r io.Reader, digest []byte, opts crypto.SignerOpts) ([]byte, error) {
	return b.sign.apply(r, digest, opts)
}

func (b borrowed) SignMessage(r io.Reader, msg []byte, opts crypto.SignerOpts) ([]byte, error) {
	return b.message.apply(r, msg, opts)
}

func (op operation) apply(r io.Reader, input []byte, opts crypto.SignerOpts) ([]byte, error) {
	if op == nil {
		return nil, pqc.ErrInvalidKey
	}
	if err := entropy.CheckReader(r); err != nil {
		return nil, err
	}
	return op(rand.Reader, input, opts)
}
