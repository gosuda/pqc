package mldsa

import (
	"crypto/fips140"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/prehash"
)

// Verify checks a pure ML-DSA signature with the empty context.
func (pk *PublicKey) Verify(message, sig []byte) error {
	return pk.VerifyContext(message, sig, "")
}

// VerifyContext checks a pure ML-DSA signature with the given context.
func (pk *PublicKey) VerifyContext(message, sig []byte, ctx string) error {
	return pk.verify(verifyCall{op: pqc.OpVerify, input: message, sig: sig, ctx: ctx})
}

// VerifyDigest checks a HashML-DSA signature without rehashing digest.
func (pk *PublicKey) VerifyDigest(digest pqc.Digest, sig []byte) error {
	return pk.VerifyDigestContext(digest, sig, "")
}

// VerifyDigestContext checks a HashML-DSA signature with the given context.
func (pk *PublicKey) VerifyDigestContext(digest pqc.Digest, sig []byte, ctx string) error {
	return pk.verify(verifyCall{op: pqc.OpVerifyDigest, digest: digest, sig: sig, ctx: ctx})
}

// VerifyExternalMu checks a signature of a 64-byte external representative.
func (pk *PublicKey) VerifyExternalMu(mu, sig []byte) error {
	return pk.verify(verifyCall{op: pqc.OpVerifyExternalMu, input: mu, sig: sig})
}

type verifyCall struct {
	op     pqc.Operation
	input  []byte
	digest pqc.Digest
	sig    []byte
	ctx    string
}

func (pk *PublicKey) verify(call verifyCall) error {
	if pk == nil {
		return pqc.ErrInvalidKey
	}
	if err := pk.Support(call.op).Reason; err != nil {
		return err
	}
	spec, err := pk.params.spec()
	if err != nil {
		return err
	}
	if len(call.ctx) > pqc.MaxContextLength {
		return pqc.ErrContextTooLong
	}
	if len(call.sig) != spec.sigSize {
		return pqc.ErrInvalidSignature
	}
	return pk.verifyValidated(spec, call)
}

func (pk *PublicKey) verifyValidated(spec paramSpec, call verifyCall) error {
	switch call.op {
	case pqc.OpVerifyExternalMu:
		if len(call.input) != MuSize {
			return pqc.ErrInvalidInput
		}
		if verifyExternalMuInternal(spec, pk.rawBytes(), call.input, call.sig) {
			return nil
		}
	case pqc.OpVerifyDigest:
		return pk.verifyDigest(spec, call)
	default:
		if pk.std.usesStdlib() {
			return pk.std.verifyPure(call.input, call.sig, call.ctx)
		}
		if verifyPureInternal(pureVerifyArgs{
			spec: spec, pkBytes: pk.rawBytes(), tr: &pk.tr, ctx: []byte(call.ctx), msg: call.input, sig: call.sig,
		}) {
			return nil
		}
	}
	return pqc.ErrInvalidSignature
}

func (pk *PublicKey) verifyDigest(spec paramSpec, call verifyCall) error {
	oid, err := prehash.OID(call.digest.Algorithm())
	if err != nil {
		return err
	}
	raw := pk.rawBytes()
	digest := call.digest.Bytes()
	if fips140.Enabled() {
		mu := computeHashMuFIPSOrCleanroom(&pk.tr, call.ctx, &oid, digest)
		if verifyMuInternal(spec, raw, &mu, call.sig) {
			return nil
		}
	} else if verifyHashInternal(hashVerifyArgs{
		spec: spec, pkBytes: raw, tr: &pk.tr, ctx: []byte(call.ctx), oid: &oid, digest: digest, sig: call.sig,
	}) {
		return nil
	}
	return pqc.ErrInvalidSignature
}
