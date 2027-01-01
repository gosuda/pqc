package mldsa

import (
	"crypto/rand"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/entropy"
	"gosuda.org/pqc/internal/prehash"
	"gosuda.org/pqc/internal/secretmem"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/rng"
)

// Options binds a signing context and optionally selects an entropy provider.
// The zero value uses the empty context and crypto/rand.
type Options struct {
	Context string
	RNG     rng.Provider
}

// Sign creates a randomized pure ML-DSA signature of message.
func (sk *PrivateKey) Sign(message []byte) ([]byte, error) {
	return sk.SignWithOptions(message, Options{})
}

// SignWithOptions creates a randomized pure ML-DSA signature with opts.
func (sk *PrivateKey) SignWithOptions(message []byte, opts Options) ([]byte, error) {
	return sk.signInternal(signCall{input: message, opts: opts})
}

// SignDeterministic creates a pure ML-DSA signature without randomization.
func (sk *PrivateKey) SignDeterministic(message []byte) ([]byte, error) {
	return sk.SignDeterministicWithOptions(message, Options{})
}

// SignDeterministicWithOptions creates a deterministic pure ML-DSA signature.
// opts.RNG must be nil.
func (sk *PrivateKey) SignDeterministicWithOptions(message []byte, opts Options) ([]byte, error) {
	return sk.signInternal(signCall{input: message, opts: opts, deterministic: true})
}

// SignDigest creates a randomized HashML-DSA signature without rehashing digest.
func (sk *PrivateKey) SignDigest(digest pqc.Digest) ([]byte, error) {
	return sk.SignDigestWithOptions(digest, Options{})
}

// SignDigestWithOptions creates a randomized HashML-DSA signature with opts.
func (sk *PrivateKey) SignDigestWithOptions(digest pqc.Digest, opts Options) ([]byte, error) {
	return sk.signDigest(digest, opts, false)
}

// SignDigestDeterministic creates a deterministic HashML-DSA signature.
func (sk *PrivateKey) SignDigestDeterministic(digest pqc.Digest) ([]byte, error) {
	return sk.SignDigestDeterministicWithOptions(digest, Options{})
}

// SignDigestDeterministicWithOptions creates a deterministic HashML-DSA signature.
// opts.RNG must be nil.
func (sk *PrivateKey) SignDigestDeterministicWithOptions(digest pqc.Digest, opts Options) ([]byte, error) {
	return sk.signDigest(digest, opts, true)
}

func (sk *PrivateKey) signDigest(digest pqc.Digest, opts Options, deterministic bool) ([]byte, error) {
	return sk.signInternal(signCall{
		input: digest.Bytes(), opts: opts, ph: digest.Algorithm(), digest: true, deterministic: deterministic,
	})
}

// SignExternalMu creates a randomized signature of a 64-byte external ML-DSA
// representative. The caller is responsible for binding it to the public key
// and message as specified by FIPS 204.
func (sk *PrivateKey) SignExternalMu(mu []byte) ([]byte, error) {
	return sk.SignExternalMuWithOptions(mu, Options{})
}

// SignExternalMuWithOptions signs an external representative with an optional
// entropy provider. opts.Context must be empty; it is already bound in mu.
func (sk *PrivateKey) SignExternalMuWithOptions(mu []byte, opts Options) ([]byte, error) {
	return sk.signExternalMu(mu, opts, false)
}

// SignExternalMuDeterministic signs a 64-byte external representative without randomization.
func (sk *PrivateKey) SignExternalMuDeterministic(mu []byte) ([]byte, error) {
	return sk.signExternalMu(mu, Options{}, true)
}

func (sk *PrivateKey) signExternalMu(mu []byte, opts Options, deterministic bool) ([]byte, error) {
	if len(mu) != MuSize {
		if err := sk.Support(pqc.OpSignExternalMu).Reason; err != nil {
			return nil, err
		}
		return nil, pqc.ErrInvalidInput
	}
	return sk.signInternal(signCall{opts: opts, externalMu: (*[MuSize]byte)(mu), deterministic: deterministic})
}

type signCall struct {
	input         []byte
	opts          Options
	ph            pqc.PreHash
	digest        bool
	hashMsg       bool
	externalMu    *[MuSize]byte
	deterministic bool
}

func (req signCall) operation() pqc.Operation {
	switch {
	case req.externalMu != nil:
		return pqc.OpSignExternalMu
	case req.digest:
		return pqc.OpSignDigest
	case req.deterministic:
		return pqc.OpSignDeterministic
	default:
		return pqc.OpSign
	}
}

func (req signCall) validate() error {
	if req.deterministic && req.opts.RNG != nil {
		return pqc.ErrInvalidInput
	}
	if req.externalMu != nil && req.opts.Context != "" {
		return pqc.ErrInvalidInput
	}
	if req.digest {
		return req.validateDigest()
	}
	return nil
}

func (req signCall) validateDigest() error {
	size := req.ph.DigestSize()
	if size == 0 {
		return pqc.ErrUnsupportedHash
	}
	if !req.hashMsg && len(req.input) != size {
		return pqc.ErrInvalidInput
	}
	return nil
}

func (sk *PrivateKey) signInternal(req signCall) ([]byte, error) {
	if sk == nil {
		return nil, pqc.ErrInvalidKey
	}
	// Context limits are part of the input format, independent of whether
	// the selected backend can sign with an expanded-only key.
	if len(req.opts.Context) > pqc.MaxContextLength {
		return nil, pqc.ErrContextTooLong
	}
	support := sk.Support(req.operation())
	if !support.Allowed {
		return nil, support.Reason
	}
	if err := req.validate(); err != nil {
		return nil, err
	}
	if req.opts.RNG != nil {
		return sk.signWithProvider(req, support.Backend)
	}
	var rnd [32]byte
	defer subtleext.Clear32(&rnd)
	if !req.deterministic && support.Backend != pqc.BackendStandard {
		_, _ = rand.Read(rnd[:])
	}
	return sk.signChecked(req, &rnd)
}

func (sk *PrivateKey) signWithProvider(req signCall, backend pqc.Backend) ([]byte, error) {
	if backend == pqc.BackendStandard {
		if err := entropy.Validate(req.opts.RNG); err != nil {
			return nil, err
		}
		return nil, pqc.ErrUnsupportedSuite
	}
	var rnd [32]byte
	defer subtleext.Clear32(&rnd)
	if err := entropy.Fill(req.opts.RNG, rnd[:]); err != nil {
		return nil, err
	}
	return sk.signChecked(req, &rnd)
}

func (sk *PrivateKey) signChecked(req signCall, rnd *[32]byte) ([]byte, error) {
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	return sk.signLocked(req, rnd)
}

// +checklocksread:sk.mu
func (sk *PrivateKey) signLocked(req signCall, rnd *[32]byte) ([]byte, error) {
	pub, err := sk.activePublicLocked()
	if err != nil {
		return nil, err
	}
	if err := sk.signSupportLocked(req.operation()).Reason; err != nil {
		return nil, err
	}
	local := sk.local
	if local == nil {
		return signStandard(&sk.std, pub, req)
	}
	spec, err := sk.params.spec()
	if err != nil {
		return nil, err
	}
	return signLocal(spec, req, rnd, &local.expanded)
}

func signStandard(std *stdPrivateBackend, pk *PublicKey, req signCall) ([]byte, error) {
	if req.externalMu != nil {
		return std.signExternalMu(req.externalMu[:], req.deterministic)
	}
	if !req.digest {
		return std.signPure(req.input, req.opts.Context, req.deterministic)
	}
	mu, err := digestMu(&pk.tr, req)
	if err != nil {
		return nil, err
	}
	defer subtleext.ClearBytes(mu[:])
	return std.signExternalMu(mu[:], req.deterministic)
}

func signLocal(spec paramSpec, req signCall, rnd *[32]byte, exp *expandedSK) ([]byte, error) {
	if req.externalMu != nil {
		return signMuCleanroom(spec, req.externalMu, rnd, exp), nil
	}
	var mu [MuSize]byte
	var err error
	tr := &exp.tr
	secretmem.Do(func() {
		if req.digest {
			mu, err = digestMu(tr, req)
		} else {
			mu = computePureMu(tr, []byte(req.opts.Context), req.input)
		}
	})
	defer subtleext.ClearBytes(mu[:])
	if err != nil {
		return nil, err
	}
	return signMuCleanroom(spec, &mu, rnd, exp), nil
}

func digestMu(tr *[MuSize]byte, req signCall) ([MuSize]byte, error) {
	oid, err := prehash.OID(req.ph)
	if err != nil {
		return [MuSize]byte{}, err
	}
	payload := req.input
	if req.hashMsg {
		var digest [64]byte
		defer subtleext.ClearBytes(digest[:])
		payload, err = prehash.Sum(&digest, req.ph, payload)
		if err != nil {
			return [MuSize]byte{}, err
		}
	}
	return computeHashMuFIPSOrCleanroom(tr, req.opts.Context, &oid, payload), nil
}

func signMuCleanroom(spec paramSpec, mu *[MuSize]byte, rnd *[32]byte, exp *expandedSK) []byte {
	sig := make([]byte, spec.sigSize)
	secretmem.Do(func() { exp.signMu(spec, mu, rnd, sig) })
	return sig
}
