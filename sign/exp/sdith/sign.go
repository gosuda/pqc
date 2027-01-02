package sdith

import (
	"crypto"
	"io"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/policy"
	"gosuda.org/pqc/internal/signadapter"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/rng"
	"gosuda.org/pqc/sign/exp/internal/sigapi"
)

// Support reports availability of seed export and signing with default entropy.
func (sk *PrivateKey) Support(op pqc.Operation) pqc.OperationSupport {
	if err := sk.checkLive(); err != nil {
		return policy.Deny(err)
	}
	switch op {
	case pqc.OpExportSeed, pqc.OpSign, pqc.OpSignDeterministic:
		return policy.Allow(pqc.BackendLocal)
	default:
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
}

func (sk *PrivateKey) checkLive() error {
	if sk == nil || sk.pub == nil {
		return pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	return sk.checkLiveLocked()
}

// +checklocksread:sk.mu
func (sk *PrivateKey) checkLiveLocked() error {
	if sk.destroyed {
		return pqc.ErrKeyDestroyed
	}
	return nil
}

// Options configures a message signature. An empty context selects the default
// domain; RNG, if non-nil, replaces crypto/rand for this call only.
type Options struct {
	Context string
	RNG     rng.Provider
}

// Sign signs msg with crypto/rand and an empty context.
func (sk *PrivateKey) Sign(msg []byte) ([]byte, error) {
	return sk.SignWithOptions(msg, Options{})
}

// SignWithOptions signs msg in opts.Context, using opts.RNG if specified.
func (sk *PrivateKey) SignWithOptions(msg []byte, opts Options) ([]byte, error) {
	if err := sk.checkLive(); err != nil {
		return nil, err
	}
	if !validSDitHContextLen(len(opts.Context)) {
		return nil, pqc.ErrContextTooLong
	}
	var extra [32]byte
	defer subtleext.ClearBytes(extra[:])
	if err := sigapi.Fill(opts.RNG, extra[:]); err != nil {
		return nil, err
	}
	return sk.signCore(msg, opts.Context, &extra)
}

// SignDeterministic signs msg without using an entropy source.
func (sk *PrivateKey) SignDeterministic(msg []byte) ([]byte, error) {
	return sk.SignDeterministicWithOptions(msg, Options{})
}

// SignDeterministicWithOptions signs msg in opts.Context without using entropy.
// opts.RNG must be nil.
func (sk *PrivateKey) SignDeterministicWithOptions(msg []byte, opts Options) ([]byte, error) {
	if opts.RNG != nil {
		return nil, pqc.ErrInvalidInput
	}
	if !validSDitHContextLen(len(opts.Context)) {
		return nil, pqc.ErrContextTooLong
	}
	return sk.signCore(msg, opts.Context, nil)
}

// AsSigner borrows sk as a crypto.MessageSigner. SDitH does not support prehashing.
func (sk *PrivateKey) AsSigner() crypto.MessageSigner {
	return signadapter.New(sk.Public, sk.signAdapter, sk.signAdapter)
}

func (sk *PrivateKey) signAdapter(_ io.Reader, msg []byte, opts crypto.SignerOpts) ([]byte, error) {
	ctx, err := sigapi.Context(opts)
	if err != nil {
		return nil, err
	}
	return sk.SignWithOptions(msg, Options{Context: ctx})
}
