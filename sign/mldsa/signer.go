package mldsa

import (
	"crypto"
	"io"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/signadapter"
)

// AsSigner returns a Go standard signer that borrows sk. It accepts only nil
// and crypto/rand.Reader as its randomness argument, and fails after the key
// is destroyed. SignMessage hashes messages in HashML-DSA mode; Sign expects
// the digest in that mode. ExternalMu always requires a representative.
func (sk *PrivateKey) AsSigner() crypto.MessageSigner {
	return signadapter.New(sk.Public, sk.signAdapter, sk.signMessageAdapter)
}

func (sk *PrivateKey) signAdapter(_ io.Reader, msg []byte, opts crypto.SignerOpts) ([]byte, error) {
	return sk.signWithSignerOpts(msg, opts, false)
}

func (sk *PrivateKey) signMessageAdapter(_ io.Reader, msg []byte, opts crypto.SignerOpts) ([]byte, error) {
	return sk.signWithSignerOpts(msg, opts, true)
}

func (sk *PrivateKey) signWithSignerOpts(msg []byte, opts crypto.SignerOpts, hashMsg bool) ([]byte, error) {
	ro, err := resolveSignerOpts(opts)
	if err != nil {
		return nil, err
	}
	options := Options{Context: ro.ctx}
	if ro.externalMu {
		return sk.SignExternalMuWithOptions(msg, options)
	}
	return sk.signInternal(signCall{
		input: msg, opts: options, ph: ro.ph,
		digest: ro.ph != pqc.PreHashNone, hashMsg: hashMsg,
	})
}

type resolvedSignOpts struct {
	ctx        string
	ph         pqc.PreHash
	externalMu bool
}

func resolveSignerOpts(opts crypto.SignerOpts) (resolvedSignOpts, error) {
	switch o := opts.(type) {
	case nil:
		return resolvedSignOpts{}, nil
	case *pqc.SignOptions:
		if o == nil {
			return resolvedSignOpts{}, nil
		}
		ph, err := o.Validate()
		if err != nil {
			return resolvedSignOpts{}, err
		}
		return resolvedSignOpts{ctx: o.Context, ph: ph, externalMu: o.ExternalMu || isStdExternalMuHash(o.Hash)}, nil
	case crypto.Hash:
		if isStdExternalMuHash(o) {
			return resolvedSignOpts{externalMu: true}, nil
		}
		ph, err := pqc.PreHashFromCryptoHash(o)
		return resolvedSignOpts{ph: ph}, err
	default:
		return resolveStdSignerOpts(opts)
	}
}
