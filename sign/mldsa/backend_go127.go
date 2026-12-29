//go:build go1.27

package mldsa

import (
	"crypto"
	"crypto/fips140"
	stdmldsa "crypto/mldsa"
	"crypto/rand"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/subtleext"
)

const stdMLDSAAvailable = true

func mldsaFIPSMode() pqc.FIPSMode {
	return pqc.FIPSOnly
}

type stdPublicBackend struct {
	pk *stdmldsa.PublicKey
}

type stdPrivateBackend struct {
	sk *stdmldsa.PrivateKey
}

func (b *stdPublicBackend) usesStdlib() bool { return b.pk != nil }

func (b *stdPrivateBackend) usesStdlib() bool { return b.sk != nil }

func toStdParams(p Parameters) (stdmldsa.Parameters, bool) {
	switch p.id {
	case param44:
		return stdmldsa.MLDSA44(), true
	case param65:
		return stdmldsa.MLDSA65(), true
	case param87:
		return stdmldsa.MLDSA87(), true
	default:
		return stdmldsa.Parameters{}, false
	}
}

func initStdPublic(p Parameters, raw []byte) (stdPublicBackend, error) {
	if !fips140.Enabled() {
		return stdPublicBackend{}, nil
	}
	sp, ok := toStdParams(p)
	if !ok {
		return stdPublicBackend{}, pqc.ErrInvalidKey
	}
	pk, err := stdmldsa.NewPublicKey(sp, raw)
	if err != nil {
		return stdPublicBackend{}, pqc.ErrInvalidKey
	}
	return stdPublicBackend{pk: pk}, nil
}

//go:noinline
func stdPubBytes(pk *stdmldsa.PublicKey) []byte {
	return pk.Bytes() // bce:allow-entry-guard(stdlib crypto/mldsa.PublicKey.Bytes inlined slice)
}

func wrapStdPrivateKey(params Parameters, stdSK *stdmldsa.PrivateKey) (*PrivateKey, error) {
	spec, err := params.spec()
	if err != nil {
		return nil, err
	}
	if stdSK == nil || stdSK.PublicKey() == nil {
		return nil, pqc.ErrInvalidKey
	}
	stdPK := stdSK.PublicKey()
	pkBytes := stdPubBytes(stdPK)
	pkSize := spec.pkSize
	if len(pkBytes) != pkSize || pkSize <= 0 || pkSize > MLDSA87PublicKeySize {
		return nil, pqc.ErrInvalidKey
	}
	seedBytes := stdSK.Bytes()
	if len(seedBytes) != SeedSize {
		subtleext.ClearBytes(seedBytes)
		return nil, pqc.ErrInvalidKey
	}
	var seedBuf [SeedSize]byte
	copy(seedBuf[:], seedBytes)
	subtleext.ClearBytes(seedBytes)

	pub := &PublicKey{params: params, rawLen: pkSize, std: stdPublicBackend{pk: stdPK}}
	copy(pub.raw[:], pkBytes)
	sumSHAKE256FIPSOrCleanroom(pub.tr[:], pkBytes)

	sk := &PrivateKey{
		params:  params,
		hasSeed: true,
		seed:    seedBuf,
		pub:     pub,
		std:     stdPrivateBackend{sk: stdSK},
	}
	subtleext.Clear32(&seedBuf)
	return sk, nil
}

func generateKeyStdlib(params Parameters) (*PrivateKey, bool, error) {
	if !fips140.Enabled() {
		return nil, false, nil
	}
	sp, ok := toStdParams(params)
	if !ok {
		return nil, true, pqc.ErrInvalidKey
	}
	stdSK, err := stdmldsa.GenerateKey(sp)
	if err != nil {
		return nil, true, pqc.ErrInvalidKey
	}
	sk, err := wrapStdPrivateKey(params, stdSK)
	return sk, true, err
}

func newPrivateKeyStdlib(params Parameters, seed []byte) (*PrivateKey, bool, error) {
	if !fips140.Enabled() {
		return nil, false, nil
	}
	sp, ok := toStdParams(params)
	if !ok {
		return nil, true, pqc.ErrInvalidKey
	}
	stdSK, err := stdmldsa.NewPrivateKey(sp, seed)
	if err != nil {
		return nil, true, pqc.ErrInvalidKey
	}
	sk, err := wrapStdPrivateKey(params, stdSK)
	return sk, true, err
}

func (b *stdPrivateBackend) release() {
	b.sk = nil
}

func (b *stdPrivateBackend) signPure(msg []byte, ctxStr string, deterministic bool) ([]byte, bool, error) {
	if b.sk == nil {
		return nil, false, nil
	}
	opts := &stdmldsa.Options{Context: ctxStr}
	if deterministic {
		sig, err := b.sk.SignDeterministic(msg, opts)
		return sig, true, err
	}
	sig, err := b.sk.Sign(rand.Reader, msg, opts)
	return sig, true, err
}

func (b *stdPrivateBackend) signExternalMu(mu []byte, deterministic bool) ([]byte, bool, error) {
	if b.sk == nil {
		return nil, false, nil
	}
	if deterministic {
		sig, err := b.sk.SignDeterministic(mu, crypto.MLDSAMu)
		return sig, true, err
	}
	sig, err := b.sk.Sign(rand.Reader, mu, crypto.MLDSAMu)
	return sig, true, err
}

func (b *stdPublicBackend) verifyPure(msg, sig []byte, ctxStr string) (bool, error) {
	if b.pk == nil {
		return false, nil
	}
	if err := stdmldsa.Verify(b.pk, msg, sig, &stdmldsa.Options{Context: ctxStr}); err != nil {
		return true, pqc.ErrInvalidSignature
	}
	return true, nil
}

func (b *stdPublicBackend) verifyExternalMu(_, _ []byte) (bool, error) {
	// Go 1.27 crypto/mldsa.Verify only accepts *Options (pure ML-DSA with optional Context),
	// not ExternalMu; fall back to the verified cleanroom verifier.
	return false, nil
}

func isStdExternalMuHash(h crypto.Hash) bool {
	return h == crypto.MLDSAMu
}

func resolveStdSignerOpts(opts crypto.SignerOpts) (resolvedSignOpts, error) {
	so, ok := opts.(*stdmldsa.Options)
	if !ok {
		return resolvedSignOpts{}, pqc.ErrInvalidInput
	}
	if so == nil {
		return resolvedSignOpts{}, nil
	}
	if len(so.Context) > pqc.MaxContextLength {
		return resolvedSignOpts{}, pqc.ErrInvalidInput
	}
	return resolvedSignOpts{ctx: so.Context}, nil
}
