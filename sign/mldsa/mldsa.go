package mldsa

import (
	"crypto"
	"crypto/fips140"
	"crypto/rand"
	"crypto/sha3"
	"crypto/subtle"
	"io"
	"sync"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/keccak"
	"gosuda.org/pqc/internal/prehash"
	"gosuda.org/pqc/internal/secretmem"
	"gosuda.org/pqc/internal/subtleext"
)

// PublicKey is an immutable FIPS 204 ML-DSA verification key.
type PublicKey struct {
	params Parameters
	raw    [MLDSA87PublicKeySize]byte
	rawLen int
	tr     [64]byte
	std    stdPublicBackend
}

// NewPublicKey parses and validates a FIPS 204 ML-DSA public key.
func NewPublicKey(params Parameters, encoding []byte) (*PublicKey, error) {
	spec, err := params.spec()
	if err != nil {
		return nil, err
	}
	pkSize := spec.pkSize
	if len(encoding) != pkSize || pkSize <= 0 || pkSize > MLDSA87PublicKeySize {
		return nil, pqc.ErrInvalidKey
	}
	stdPub, err := initStdPublic(params, encoding)
	if err != nil {
		return nil, err
	}
	pk := &PublicKey{params: params, rawLen: pkSize, std: stdPub}
	copy(pk.raw[:], encoding)
	sumSHAKE256FIPSOrCleanroom(pk.tr[:], pk.raw[:pkSize])
	return pk, nil
}

func sumSHAKE256FIPSOrCleanroom(dst, src []byte) {
	if fips140.Enabled() {
		xof := sha3.NewSHAKE256()
		_, _ = xof.Write(src)
		_, _ = xof.Read(dst)
		return
	}
	keccak.SumSHAKE256(dst, src)
}

func copyCtxBytes(dst *[pqc.MaxContextLength]byte, ctx string) ([]byte, bool) {
	n := len(ctx)
	if n > len(dst) {
		return nil, false
	}
	copy(dst[:n], ctx)
	return dst[:n], true
}

func computeHashMuFIPSOrCleanroom(tr *[64]byte, ctx string, oid *[prehash.OIDSize]byte, digest []byte) [MuSize]byte {
	var ctxBuf [pqc.MaxContextLength]byte
	ctxBytes, ok := copyCtxBytes(&ctxBuf, ctx)
	if !ok {
		return [MuSize]byte{}
	}
	if !fips140.Enabled() {
		return computeHashMu(tr, ctxBytes, oid, digest)
	}
	var out [MuSize]byte
	xof := sha3.NewSHAKE256()
	_, _ = xof.Write(tr[:])
	hdr := [2]byte{1, byte(len(ctxBytes) & 0xFF)}
	_, _ = xof.Write(hdr[:])
	if len(ctxBytes) > 0 {
		_, _ = xof.Write(ctxBytes)
	}
	_, _ = xof.Write(oid[:])
	_, _ = xof.Write(digest)
	_, _ = xof.Read(out[:])
	return out
}

// Parameters returns the ML-DSA parameter set of pk.
func (pk *PublicKey) Parameters() Parameters {
	if pk == nil {
		return Parameters{}
	}
	return pk.params
}

func (pk *PublicKey) rawBytes() []byte {
	if pk == nil {
		return nil
	}
	n := pk.rawLen
	if n < MLDSA44PublicKeySize || n > len(pk.raw) {
		return nil
	}
	return pk.raw[:n]
}

// Bytes returns a fresh copy of the encoded FIPS 204 public key.
//
//go:noinline
func (pk *PublicKey) Bytes() []byte {
	raw := pk.rawBytes()
	if raw == nil {
		return nil
	}
	out := make([]byte, len(raw))
	copy(out, raw)
	return out
}

// Equal reports whether pk and x represent the same ML-DSA public key.
func (pk *PublicKey) Equal(x crypto.PublicKey) bool {
	other, ok := x.(*PublicKey)
	if !ok || pk == nil || other == nil || pk.params != other.params {
		return false
	}
	a, b := pk.rawBytes(), other.rawBytes()
	if a == nil || b == nil {
		return false
	}
	return subtle.ConstantTimeCompare(a, b) == 1
}

// PrivateKey is a FIPS 204 ML-DSA signing key implementing crypto.Signer and crypto.MessageSigner.
type PrivateKey struct {
	mu sync.RWMutex
	// +checklocks:mu
	destroyed bool
	params    Parameters
	// +checklocks:mu
	hasSeed bool
	// +checklocks:mu
	seed [SeedSize]byte
	// +checklocks:mu
	skRaw [MLDSA87ExpandedKeySize]byte
	// +checklocks:mu
	skLen int
	// +checklocks:mu
	expanded expandedSK
	pub      *PublicKey
	// +checklocks:mu
	std stdPrivateBackend
}

// GenerateKey generates a fresh random FIPS 204 ML-DSA private key.
// Under GODEBUG=fips140=on on Go 1.27+, key generation delegates directly to Go stdlib crypto/mldsa.
func GenerateKey(params Parameters) (*PrivateKey, error) {
	if _, err := params.spec(); err != nil {
		return nil, err
	}
	if sk, ok, err := generateKeyStdlib(params); ok {
		return sk, err
	}
	var seed [SeedSize]byte
	_, _ = rand.Read(seed[:])
	sk, err := NewPrivateKey(params, seed[:])
	subtleext.Clear32(&seed)
	return sk, err
}

// NewPrivateKey derives an ML-DSA private key from a 32-byte FIPS 204 seed (xi).
// Under GODEBUG=fips140=on on Go 1.27+, key derivation delegates directly to Go stdlib crypto/mldsa.
func NewPrivateKey(params Parameters, seed []byte) (*PrivateKey, error) {
	spec, err := params.spec()
	if err != nil {
		return nil, err
	}
	pkSize, skSize := spec.pkSize, spec.skSize
	if len(seed) != SeedSize || pkSize <= 0 || pkSize > MLDSA87PublicKeySize || skSize <= 0 || skSize > MLDSA87ExpandedKeySize {
		return nil, pqc.ErrInvalidKey
	}
	if sk, ok, stdErr := newPrivateKeyStdlib(params, seed); ok {
		return sk, stdErr
	}
	return newPrivateKeyCleanroom(params, spec, seed)
}

func newPrivateKeyCleanroom(params Parameters, spec paramSpec, seed []byte) (*PrivateKey, error) {
	pkSize, skSize := spec.pkSize, spec.skSize
	if pkSize <= 0 || pkSize > MLDSA87PublicKeySize || skSize <= 0 || skSize > MLDSA87ExpandedKeySize {
		return nil, pqc.ErrInvalidKey
	}
	var seedBuf [SeedSize]byte
	var skBuf [MLDSA87ExpandedKeySize]byte
	var exp expandedSK
	var pkBuf [MLDSA87PublicKeySize]byte
	copy(seedBuf[:], seed)

	pkSlice := pkBuf[:pkSize]
	skSlice := skBuf[:skSize]
	secretmem.Do(func() {
		keyGenInternal(spec, &seedBuf, pkSlice, skSlice)
		decodeSK(spec, skSlice, &exp)
	})
	pub := &PublicKey{params: params, rawLen: pkSize, tr: exp.tr}
	copy(pub.raw[:], pkSlice)
	sk := &PrivateKey{
		params:   params,
		hasSeed:  true,
		seed:     seedBuf,
		skRaw:    skBuf,
		skLen:    skSize,
		expanded: exp,
		pub:      pub,
	}
	subtleext.Clear32(&seedBuf)
	subtleext.ClearBytes(skBuf[:])
	clearExpandedSK(&exp)
	return sk, nil
}

// NewPrivateKeyFromExpanded loads an expanded FIPS 204 ML-DSA secret key and validates its components.
func NewPrivateKeyFromExpanded(params Parameters, encoded []byte) (*PrivateKey, error) {
	spec, err := params.spec()
	if err != nil {
		return nil, err
	}
	pkSize, skSize := spec.pkSize, spec.skSize
	if pkSize <= 0 || pkSize > MLDSA87PublicKeySize || skSize <= 0 || skSize > MLDSA87ExpandedKeySize {
		return nil, pqc.ErrInvalidKey
	}
	var exp expandedSK
	var pkBuf [MLDSA87PublicKeySize]byte
	pkSlice := pkBuf[:pkSize]
	var valid bool
	secretmem.Do(func() {
		valid = decodeSK(spec, encoded, &exp) && verifyExpandedConsistency(spec, &exp, pkSlice)
	})
	if !valid {
		clearExpandedSK(&exp)
		return nil, pqc.ErrInvalidKey
	}
	pub, err := NewPublicKey(params, pkSlice)
	if err != nil {
		clearExpandedSK(&exp)
		return nil, err
	}
	var skBuf [MLDSA87ExpandedKeySize]byte
	copy(skBuf[:], encoded)
	sk := &PrivateKey{
		params:   params,
		hasSeed:  false,
		skRaw:    skBuf,
		skLen:    skSize,
		expanded: exp,
		pub:      pub,
	}
	subtleext.ClearBytes(skBuf[:])
	clearExpandedSK(&exp)
	return sk, nil
}

func verifyExpandedConsistency(spec paramSpec, exp *expandedSK, pkOut []byte) bool {
	t0Match := derivePKFromExpandedSK(spec, exp, pkOut)
	var gotTR [64]byte
	sumSHAKE256FIPSOrCleanroom(gotTR[:], pkOut)
	return t0Match && subtle.ConstantTimeCompare(gotTR[:], exp.tr[:]) == 1
}

// +checklocksread:sk.mu
func (sk *PrivateKey) isInitializedLocked() bool {
	return sk.skLen > 0 || sk.std.usesStdlib()
}

// +checklocksread:sk.mu
func (sk *PrivateKey) fipsSignRejectedLocked(req signCall) bool {
	if !stdMLDSAAvailable || !fips140.Enabled() {
		return false
	}
	if !sk.std.usesStdlib() {
		return true
	}
	return req.r != nil && req.r != rand.Reader && !req.deterministic
}

// Parameters returns the ML-DSA parameter set of sk.
func (sk *PrivateKey) Parameters() Parameters {
	if sk == nil {
		return Parameters{}
	}
	return sk.params
}

// PublicKey returns the immutable verification key corresponding to sk.
func (sk *PrivateKey) PublicKey() *PublicKey {
	if sk == nil {
		return nil
	}
	return sk.pub
}

// Public implements crypto.Signer.
func (sk *PrivateKey) Public() crypto.PublicKey {
	pk := sk.PublicKey()
	if pk == nil {
		return nil
	}
	return pk
}

// Seed returns a fresh copy of the 32-byte FIPS 204 seed (xi), or pqc.ErrNoSeed if loaded from an expanded key.
func (sk *PrivateKey) Seed() ([]byte, error) {
	out := make([]byte, SeedSize)
	if err := sk.SeedTo(out); err != nil {
		return nil, err
	}
	return out, nil
}

// SeedTo writes the 32-byte FIPS 204 seed (xi) into dst without allocating.
func (sk *PrivateKey) SeedTo(dst []byte) error {
	if sk == nil {
		return pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed {
		return pqc.ErrKeyDestroyed
	}
	if !sk.isInitializedLocked() {
		return pqc.ErrInvalidKey
	}
	if !sk.hasSeed {
		return pqc.ErrNoSeed
	}
	if len(dst) != SeedSize {
		return pqc.ErrShortBuffer
	}
	copy(dst, sk.seed[:])
	return nil
}

// +checklocksread:sk.mu
func (sk *PrivateKey) skBytesLocked() []byte {
	n := sk.skLen
	if n <= 0 || n > len(sk.skRaw) {
		return nil
	}
	return sk.skRaw[:n]
}

// ExpandedBytes returns a fresh copy of the expanded FIPS 204 secret key.
// Under GODEBUG=fips140=on on Go 1.27+, stdlib-delegated ML-DSA keys return
// pqc.ErrUnsupportedSuite because Go stdlib crypto/mldsa exports seeds only.
func (sk *PrivateKey) ExpandedBytes() ([]byte, error) {
	if sk == nil {
		return nil, pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed {
		return nil, pqc.ErrKeyDestroyed
	}
	if !sk.isInitializedLocked() {
		return nil, pqc.ErrInvalidKey
	}
	if fips140.Enabled() && sk.skLen == 0 {
		return nil, pqc.ErrUnsupportedSuite
	}
	raw := sk.skBytesLocked()
	if raw == nil {
		return nil, pqc.ErrInvalidKey
	}
	out := make([]byte, len(raw))
	copy(out, raw)
	return out, nil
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
		return resolvedSignOpts{
			ctx:        o.Context,
			ph:         ph,
			externalMu: o.ExternalMu || isStdExternalMuHash(o.Hash),
		}, nil
	case crypto.Hash:
		if isStdExternalMuHash(o) {
			return resolvedSignOpts{externalMu: true}, nil
		}
		ph, err := pqc.PreHashFromCryptoHash(o)
		if err != nil {
			return resolvedSignOpts{}, err
		}
		return resolvedSignOpts{ph: ph}, nil
	default:
		return resolveStdSignerOpts(opts)
	}
}

type signCall struct {
	r             io.Reader
	input         []byte
	ro            resolvedSignOpts
	hashMsg       bool
	deterministic bool
}

// Sign implements crypto.Signer. In PreHash mode digestOrMsg is a caller-computed digest;
// in ExternalMu mode it must be a 64-byte mu; in pure mode it is the full message.
func (sk *PrivateKey) Sign(r io.Reader, digestOrMsg []byte, opts crypto.SignerOpts) ([]byte, error) {
	ro, err := resolveSignerOpts(opts)
	if err != nil {
		return nil, err
	}
	return sk.signInternal(signCall{r: r, input: digestOrMsg, ro: ro})
}

// SignMessage implements crypto.MessageSigner. In PreHash mode msg is hashed internally.
func (sk *PrivateKey) SignMessage(r io.Reader, msg []byte, opts crypto.SignerOpts) ([]byte, error) {
	ro, err := resolveSignerOpts(opts)
	if err != nil {
		return nil, err
	}
	return sk.signInternal(signCall{r: r, input: msg, ro: ro, hashMsg: true})
}

// SignDeterministic signs msg deterministically (rnd = 0^32). In PreHash mode msg is hashed internally.
func (sk *PrivateKey) SignDeterministic(msg []byte, opts crypto.SignerOpts) ([]byte, error) {
	ro, err := resolveSignerOpts(opts)
	if err != nil {
		return nil, err
	}
	return sk.signInternal(signCall{input: msg, ro: ro, hashMsg: true, deterministic: true})
}

func (sk *PrivateKey) signInternal(req signCall) ([]byte, error) {
	if sk == nil {
		return nil, pqc.ErrInvalidKey
	}
	spec, err := sk.params.spec()
	if err != nil {
		return nil, err
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed {
		return nil, pqc.ErrKeyDestroyed
	}
	if !sk.isInitializedLocked() {
		return nil, pqc.ErrInvalidKey
	}
	if sk.fipsSignRejectedLocked(req) {
		return nil, pqc.ErrUnsupportedSuite
	}
	if req.ro.externalMu {
		return sk.signExternalMuLocked(spec, req)
	}
	if req.ro.ph != pqc.PreHashNone {
		return sk.signPreHashLocked(spec, req)
	}
	return sk.signPureLocked(spec, req)
}

func readSignRandom(r io.Reader, deterministic bool) ([32]byte, error) {
	var rnd [32]byte
	if deterministic {
		return rnd, nil
	}
	if r == nil {
		r = rand.Reader
	}
	if _, err := io.ReadFull(r, rnd[:]); err != nil {
		return rnd, pqc.ErrInvalidInput
	}
	return rnd, nil
}

// +checklocksread:sk.mu
func (sk *PrivateKey) signPureLocked(spec paramSpec, req signCall) ([]byte, error) {
	if req.r == nil || req.r == rand.Reader || req.deterministic {
		if sig, handled, err := sk.std.signPure(req.input, req.ro.ctx, req.deterministic); handled {
			return sig, err
		}
	}
	if stdMLDSAAvailable && fips140.Enabled() {
		return nil, pqc.ErrUnsupportedSuite
	}
	var ctxBuf [pqc.MaxContextLength]byte
	ctxBytes, ok := copyCtxBytes(&ctxBuf, req.ro.ctx)
	if !ok {
		return nil, pqc.ErrInvalidInput
	}
	tr := &sk.expanded.tr
	var mu [MuSize]byte
	secretmem.Do(func() {
		mu = computePureMu(tr, ctxBytes, req.input)
	})
	sig, err := sk.signMuCleanroomLocked(spec, req.r, &mu, req.deterministic)
	subtleext.ClearBytes(mu[:])
	return sig, err
}

// +checklocksread:sk.mu
func (sk *PrivateKey) signExternalMuLocked(spec paramSpec, req signCall) ([]byte, error) {
	if len(req.input) != MuSize {
		return nil, pqc.ErrInvalidInput
	}
	if req.r == nil || req.r == rand.Reader || req.deterministic {
		if sig, handled, err := sk.std.signExternalMu(req.input, req.deterministic); handled {
			return sig, err
		}
	}
	if stdMLDSAAvailable && fips140.Enabled() {
		return nil, pqc.ErrUnsupportedSuite
	}
	var mu [MuSize]byte
	copy(mu[:], req.input)
	sig, err := sk.signMuCleanroomLocked(spec, req.r, &mu, req.deterministic)
	subtleext.ClearBytes(mu[:])
	return sig, err
}

func resolvePreHashDigest(dst *[64]byte, req signCall) ([]byte, error) {
	if req.hashMsg {
		return prehash.Sum(dst, req.ro.ph, req.input)
	}
	if len(req.input) != req.ro.ph.DigestSize() {
		return nil, pqc.ErrInvalidInput
	}
	return req.input, nil
}

// +checklocksread:sk.mu
func (sk *PrivateKey) signMuWithStdlibOrCleanroomLocked(spec paramSpec, req signCall, mu *[MuSize]byte) ([]byte, error) {
	if req.r == nil || req.r == rand.Reader || req.deterministic {
		if sig, handled, err := sk.std.signExternalMu(mu[:], req.deterministic); handled {
			return sig, err
		}
	}
	if stdMLDSAAvailable && fips140.Enabled() {
		return nil, pqc.ErrUnsupportedSuite
	}
	return sk.signMuCleanroomLocked(spec, req.r, mu, req.deterministic)
}

// +checklocksread:sk.mu
func (sk *PrivateKey) signPreHashLocked(spec paramSpec, req signCall) ([]byte, error) {
	if sk.pub == nil {
		return nil, pqc.ErrInvalidKey
	}
	oid, err := prehash.OID(req.ro.ph)
	if err != nil {
		return nil, err
	}
	var mu [MuSize]byte
	digest := func() {
		var digestBuf [64]byte
		defer subtleext.ClearBytes(digestBuf[:])
		var payload []byte
		payload, err = resolvePreHashDigest(&digestBuf, req)
		if err == nil {
			mu = computeHashMuFIPSOrCleanroom(&sk.pub.tr, req.ro.ctx, &oid, payload)
		}
	}
	if fips140.Enabled() {
		digest()
	} else {
		secretmem.Do(digest)
	}
	if err != nil {
		return nil, err
	}
	defer subtleext.ClearBytes(mu[:])
	return sk.signMuWithStdlibOrCleanroomLocked(spec, req, &mu)
}

// +checklocksread:sk.mu
func (sk *PrivateKey) signMuCleanroomLocked(spec paramSpec, r io.Reader, mu *[MuSize]byte, deterministic bool) ([]byte, error) {
	rnd, err := readSignRandom(r, deterministic)
	if err != nil {
		return nil, err
	}
	sig := make([]byte, spec.sigSize)
	exp := &sk.expanded
	secretmem.Do(func() {
		exp.signMu(spec, mu, &rnd, sig)
		subtleext.Clear32(&rnd)
	})
	return sig, nil
}

// Verify checks a FIPS 204 ML-DSA signature over msg (pure, ExternalMu, or HashML-DSA).
func Verify(pk *PublicKey, msg, sig []byte, opts *pqc.SignOptions) error {
	return verifyCore(verifyCall{pk: pk, input: msg, sig: sig, opts: opts, hashMsg: true})
}

// VerifyDigest checks a HashML-DSA signature over a caller-computed pre-hash digest.
func VerifyDigest(pk *PublicKey, digest, sig []byte, opts *pqc.SignOptions) error {
	if opts == nil || opts.ExternalMu || isStdExternalMuHash(opts.Hash) || (opts.Hash == 0 && opts.PreHash == pqc.PreHashNone) {
		return pqc.ErrInvalidInput
	}
	return verifyCore(verifyCall{pk: pk, input: digest, sig: sig, opts: opts, hashMsg: false})
}

type verifyCall struct {
	pk      *PublicKey
	input   []byte
	sig     []byte
	opts    *pqc.SignOptions
	hashMsg bool
}

type verifyReq struct {
	spec    paramSpec
	pk      *PublicKey
	input   []byte
	sig     []byte
	ro      resolvedSignOpts
	hashMsg bool
}

func verifyCore(call verifyCall) error {
	if call.pk == nil || call.pk.rawLen == 0 {
		return pqc.ErrInvalidKey
	}
	spec, err := call.pk.params.spec()
	if err != nil {
		return err
	}
	ro, err := resolveSignerOpts(call.opts)
	if err != nil {
		return err
	}
	if fipsVerifyRejected(ro) {
		return pqc.ErrUnsupportedSuite
	}
	if len(call.sig) != spec.sigSize {
		return pqc.ErrInvalidSignature
	}
	return verifyValidated(verifyReq{
		spec:    spec,
		pk:      call.pk,
		input:   call.input,
		sig:     call.sig,
		ro:      ro,
		hashMsg: call.hashMsg,
	})
}

func fipsVerifyRejected(ro resolvedSignOpts) bool {
	return stdMLDSAAvailable && fips140.Enforced() && (ro.externalMu || ro.ph != pqc.PreHashNone)
}

func verifyValidated(req verifyReq) error {
	if req.ro.externalMu {
		return verifyExternalMu(req)
	}
	if req.ro.ph == pqc.PreHashNone {
		return verifyPure(req)
	}
	return verifyPreHash(req)
}

func verifyPure(req verifyReq) error {
	if handled, err := req.pk.std.verifyPure(req.input, req.sig, req.ro.ctx); handled {
		return err
	}
	var ctxBuf [pqc.MaxContextLength]byte
	ctxBytes, ok := copyCtxBytes(&ctxBuf, req.ro.ctx)
	if !ok {
		return pqc.ErrInvalidInput
	}
	raw := req.pk.rawBytes()
	if raw == nil || !verifyPureInternal(pureVerifyArgs{
		spec: req.spec, pkBytes: raw, tr: &req.pk.tr, ctx: ctxBytes, msg: req.input, sig: req.sig,
	}) {
		return pqc.ErrInvalidSignature
	}
	return nil
}

func verifyExternalMu(req verifyReq) error {
	if len(req.input) != MuSize {
		return pqc.ErrInvalidInput
	}
	if handled, err := req.pk.std.verifyExternalMu(req.input, req.sig); handled {
		return err
	}
	raw := req.pk.rawBytes()
	if raw == nil || !verifyExternalMuInternal(req.spec, raw, req.input, req.sig) {
		return pqc.ErrInvalidSignature
	}
	return nil
}

func checkMuVerify(spec paramSpec, pk *PublicKey, mu *[MuSize]byte, sig []byte) error {
	if handled, err := pk.std.verifyExternalMu(mu[:], sig); handled {
		return err
	}
	raw := pk.rawBytes()
	if raw == nil || !verifyMuInternal(spec, raw, mu, sig) {
		return pqc.ErrInvalidSignature
	}
	return nil
}

func verifyHashCleanroom(req verifyReq, oid *[prehash.OIDSize]byte, digest []byte) error {
	var ctxBuf [pqc.MaxContextLength]byte
	ctxBytes, ok := copyCtxBytes(&ctxBuf, req.ro.ctx)
	if !ok {
		return pqc.ErrInvalidInput
	}
	raw := req.pk.rawBytes()
	if raw == nil || !verifyHashInternal(hashVerifyArgs{
		spec: req.spec, pkBytes: raw, tr: &req.pk.tr, ctx: ctxBytes, oid: oid, digest: digest, sig: req.sig,
	}) {
		return pqc.ErrInvalidSignature
	}
	return nil
}

func verifyPreHash(req verifyReq) error {
	oid, err := prehash.OID(req.ro.ph)
	if err != nil {
		return err
	}
	var digestBuf [64]byte
	digest := req.input
	if req.hashMsg {
		digest, err = prehash.Sum(&digestBuf, req.ro.ph, req.input)
		if err != nil {
			return err
		}
	} else if len(digest) != req.ro.ph.DigestSize() {
		return pqc.ErrInvalidInput
	}
	if fips140.Enabled() {
		mu := computeHashMuFIPSOrCleanroom(&req.pk.tr, req.ro.ctx, &oid, digest)
		return checkMuVerify(req.spec, req.pk, &mu, req.sig)
	}
	return verifyHashCleanroom(req, &oid, digest)
}

// Destroy wipes private key material and marks sk unusable. Repeated calls are idempotent.
func (sk *PrivateKey) Destroy() {
	if sk == nil {
		return
	}
	sk.mu.Lock()
	defer sk.mu.Unlock()
	if sk.destroyed || !sk.isInitializedLocked() {
		return
	}
	subtleext.Clear32(&sk.seed)
	subtleext.ClearBytes(sk.skRaw[:])
	clearExpandedSK(&sk.expanded)
	sk.skLen = 0
	sk.hasSeed = false
	sk.std.release()
	sk.destroyed = true
}
