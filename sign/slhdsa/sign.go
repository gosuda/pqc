package slhdsa

import (
	"crypto"
	"crypto/rand"
	"io"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/entropy"
	"gosuda.org/pqc/internal/prehash"
	"gosuda.org/pqc/internal/secretmem"
	"gosuda.org/pqc/internal/signadapter"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/rng"
)

// Options configures a signature. Context is at most 255 bytes. RNG is
// optional for randomized signatures and must be nil for deterministic ones.
type Options struct {
	Context string
	RNG     rng.Provider
}

// Sign signs message with default entropy and no context. It pre-hashes
// message only if the key is bound to HashSLH-DSA.
func (sk *PrivateKey) Sign(message []byte) ([]byte, error) {
	return sk.SignWithOptions(message, Options{})
}

// SignWithOptions signs message with the given context and optional RNG.
// It uses the same signature mode as Sign.
func (sk *PrivateKey) SignWithOptions(message []byte, opts Options) ([]byte, error) {
	return sk.sign(message, opts, sk.Parameters().ph, pqc.OpSign)
}

// SignDigest signs a precomputed digest without hashing it again.
func (sk *PrivateKey) SignDigest(digest pqc.Digest) ([]byte, error) {
	return sk.SignDigestWithOptions(digest, Options{})
}

// SignDigestWithOptions signs a precomputed digest with the given context and
// optional RNG. Its algorithm must match the key's binding, if any.
func (sk *PrivateKey) SignDigestWithOptions(digest pqc.Digest, opts Options) ([]byte, error) {
	return sk.sign(digest.Bytes(), opts, digest.Algorithm(), pqc.OpSignDigest)
}

// SignDeterministic signs message deterministically using PK.seed instead of
// fresh randomness, in the same signature mode as Sign.
func (sk *PrivateKey) SignDeterministic(message []byte) ([]byte, error) {
	return sk.SignDeterministicWithOptions(message, Options{})
}

// SignDeterministicWithOptions signs message deterministically with the given
// context. opts.RNG must be nil.
func (sk *PrivateKey) SignDeterministicWithOptions(message []byte, opts Options) ([]byte, error) {
	return sk.sign(message, opts, sk.Parameters().ph, pqc.OpSignDeterministic)
}

// AsSigner borrows sk as a crypto.MessageSigner. Sign takes an already computed
// digest in HashSLH-DSA mode; SignMessage takes the original message. Nil
// options default to the key's mode, and a conflicting hash is rejected.
// Only nil and crypto/rand.Reader are allowed as randomness arguments.
func (sk *PrivateKey) AsSigner() crypto.MessageSigner {
	return signadapter.New(sk.Public, sk.signAdapter, sk.signMessageAdapter)
}

func (sk *PrivateKey) signAdapter(_ io.Reader, input []byte, opts crypto.SignerOpts) ([]byte, error) {
	return sk.adapterSign(input, opts, false)
}

func (sk *PrivateKey) signMessageAdapter(_ io.Reader, input []byte, opts crypto.SignerOpts) ([]byte, error) {
	return sk.adapterSign(input, opts, true)
}

func (sk *PrivateKey) adapterSign(input []byte, opts crypto.SignerOpts, message bool) ([]byte, error) {
	pk, err := sk.livePublic()
	if err != nil {
		return nil, err
	}
	domain, err := adapterDomain(pk.params.ph, opts)
	if err != nil {
		return nil, err
	}
	op := pqc.OpSign
	if !message && domain.ph != pqc.PreHashNone {
		op = pqc.OpSignDigest
	}
	return sk.sign(input, Options{Context: domain.ctx}, domain.ph, op)
}

type signatureDomain struct {
	ctx string
	ph  pqc.PreHash
}

func adapterDomain(defaultPH pqc.PreHash, opts crypto.SignerOpts) (signatureDomain, error) {
	switch o := opts.(type) {
	case nil:
		return signatureDomain{ph: defaultPH}, nil
	case crypto.Hash:
		ph, err := pqc.PreHashFromCryptoHash(o)
		return signatureDomain{ph: ph}, err
	case *pqc.SignOptions:
		return adapterOptionsDomain(defaultPH, o)
	default:
		return signatureDomain{}, pqc.ErrInvalidInput
	}
}

func adapterOptionsDomain(defaultPH pqc.PreHash, opts *pqc.SignOptions) (signatureDomain, error) {
	if opts == nil {
		return signatureDomain{ph: defaultPH}, nil
	}
	if opts.ExternalMu {
		return signatureDomain{}, pqc.ErrInvalidInput
	}
	ph, err := opts.Validate()
	if err != nil {
		return signatureDomain{}, err
	}
	if ph == pqc.PreHashNone {
		if opts.Hash != 0 {
			return signatureDomain{}, pqc.ErrInvalidInput
		}
		ph = defaultPH
	}
	return signatureDomain{ctx: opts.Context, ph: ph}, nil
}

func (sk *PrivateKey) sign(input []byte, opts Options, ph pqc.PreHash, op pqc.Operation) ([]byte, error) {
	pk, err := sk.livePublic()
	if err != nil {
		return nil, err
	}
	return sk.signWithPublic(pk, signRequest{input, opts, ph, op})
}

type signRequest struct {
	input []byte
	opts  Options
	ph    pqc.PreHash
	op    pqc.Operation
}

func (sk *PrivateKey) signWithPublic(pk *PublicKey, req signRequest) ([]byte, error) {
	input, opts, ph, op := req.input, req.opts, req.ph, req.op
	if err := pk.params.signatureSupport(op).Reason; err != nil {
		return nil, err
	}
	domain := signatureDomain{ctx: opts.Context, ph: ph}
	var prefixBuf [2 + pqc.MaxContextLength + prehash.OIDSize]byte
	isDigest := op == pqc.OpSignDigest
	prefix, err := domain.prefix(pk.params, &prefixBuf, input, isDigest)
	if err != nil {
		return nil, err
	}

	spec, _ := pk.params.spec()
	n := spec.n
	var random [maxN]byte
	defer subtleext.ClearBytes(random[:])
	optRand, err := signatureRandomness(sliceRange(pk.raw[:], 0, n), sliceRange(random[:], 0, n), opts.RNG, op)
	if err != nil {
		return nil, err
	}

	var raw [maxSKSize]byte
	defer subtleext.ClearBytes(raw[:])
	if err := sk.snapshotSecret(sliceRange(raw[:], 0, 2*n)); err != nil {
		return nil, err
	}
	copy(sliceRange(raw[:], 2*n, 4*n), pk.rawBytes())
	var sig []byte
	secretmem.Do(func() {
		var digest [64]byte
		defer subtleext.ClearBytes(digest[:])
		var payload []byte
		payload, err = signaturePayload(&digest, input, ph, isDigest)
		if err != nil {
			return
		}
		sig = make([]byte, spec.sigSize)
		signInternal(spec, slhSignArgs{sk: raw[:], optRand: optRand, mPrefix: prefix, msg: payload}, sig)
	})
	return sig, err
}

func signatureRandomness(pkSeed, rnd []byte, provider rng.Provider, op pqc.Operation) ([]byte, error) {
	switch {
	case op == pqc.OpSignDeterministic:
		if provider != nil {
			return nil, pqc.ErrInvalidInput
		}
		return pkSeed, nil
	case provider != nil:
		if err := entropy.Fill(provider, rnd); err != nil {
			return nil, err
		}
	default:
		_, _ = rand.Read(rnd)
	}
	return rnd, nil
}

func validDigest(ph pqc.PreHash, digest []byte) bool {
	return ph != pqc.PreHashNone && len(digest) == ph.DigestSize()
}

func signaturePayload(dst *[64]byte, input []byte, ph pqc.PreHash, isDigest bool) ([]byte, error) {
	if isDigest || ph == pqc.PreHashNone {
		return input, nil
	}
	return prehash.Sum(dst, ph, input)
}

func (d signatureDomain) prefix(p Parameters, dst *[2 + pqc.MaxContextLength + prehash.OIDSize]byte, input []byte, isDigest bool) ([]byte, error) {
	if p.bound && p.ph != d.ph {
		return nil, pqc.ErrInvalidInput
	}
	ctx, ph := d.ctx, d.ph
	if len(ctx) > pqc.MaxContextLength {
		return nil, pqc.ErrContextTooLong
	}
	if isDigest && !validDigest(ph, input) {
		return nil, pqc.ErrInvalidInput
	}
	dst[0] = 0x00
	dst[1] = byte(len(ctx)) //nolint:gosec // validated <= 255
	copy(dst[2:], ctx)
	n := 2 + len(ctx)
	if ph == pqc.PreHashNone {
		return dst[:n], nil
	}
	oid, err := prehash.OID(ph)
	if err != nil {
		return nil, err
	}
	dst[0] = 0x01
	copy(dst[n:], oid[:])
	return dst[:n+prehash.OIDSize], nil
}

// Verify checks a signature over message without a context, in the key's mode.
func (pk *PublicKey) Verify(message, sig []byte) error {
	return pk.VerifyContext(message, sig, "")
}

// VerifyContext checks a signature over message with the given context. It
// pre-hashes message only if the key is bound to HashSLH-DSA.
func (pk *PublicKey) VerifyContext(message, sig []byte, context string) error {
	return pk.verify(message, sig, signatureDomain{ctx: context, ph: pk.Parameters().ph}, pqc.OpVerify)
}

// VerifyDigest checks a HashSLH-DSA signature against a precomputed digest.
func (pk *PublicKey) VerifyDigest(digest pqc.Digest, sig []byte) error {
	return pk.VerifyDigestContext(digest, sig, "")
}

// VerifyDigestContext checks a HashSLH-DSA signature against a precomputed
// digest and context. Its algorithm must match the key's binding, if any.
func (pk *PublicKey) VerifyDigestContext(digest pqc.Digest, sig []byte, context string) error {
	return pk.verify(digest.Bytes(), sig, signatureDomain{ctx: context, ph: digest.Algorithm()}, pqc.OpVerifyDigest)
}

func (pk *PublicKey) verify(input, sig []byte, domain signatureDomain, op pqc.Operation) error {
	if pk == nil || pk.rawLen == 0 {
		return pqc.ErrInvalidKey
	}
	if err := pk.params.signatureSupport(op).Reason; err != nil {
		return err
	}
	var prefixBuf [2 + pqc.MaxContextLength + prehash.OIDSize]byte
	isDigest := op == pqc.OpVerifyDigest
	prefix, err := domain.prefix(pk.params, &prefixBuf, input, isDigest)
	if err != nil {
		return err
	}
	var digest [64]byte
	payload, err := signaturePayload(&digest, input, domain.ph, isDigest)
	if err != nil {
		return err
	}
	spec, _ := pk.params.spec()
	if !verifyInternal(spec, pk.rawBytes(), sig, [2][]byte{prefix, payload}) {
		return pqc.ErrInvalidSignature
	}
	return nil
}
