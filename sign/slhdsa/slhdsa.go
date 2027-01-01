package slhdsa

import (
	"crypto"
	"crypto/rand"
	"crypto/subtle"
	"io"
	"sync"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/prehash"
	"gosuda.org/pqc/internal/secretmem"
	"gosuda.org/pqc/internal/subtleext"
)

// PublicKey is an immutable FIPS 205 SLH-DSA verification key (PK.seed || PK.root).
type PublicKey struct {
	params Parameters
	raw    [maxPKSize]byte
	rawLen int
}

// NewPublicKey parses a FIPS 205 SLH-DSA public key (2*n bytes).
func NewPublicKey(params Parameters, encoding []byte) (*PublicKey, error) {
	spec, err := params.spec()
	if err != nil {
		return nil, err
	}
	n := spec.n
	if n <= 0 || n > maxN || len(encoding) != 2*n {
		return nil, pqc.ErrInvalidKey
	}
	pk := &PublicKey{params: params, rawLen: 2 * n}
	copy(pk.raw[:], encoding)
	return pk, nil
}

// Parameters returns the SLH-DSA parameter set of pk.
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
	if n <= 0 || n > len(pk.raw) {
		return nil
	}
	return pk.raw[:n]
}

// Bytes returns a fresh copy of the 2*n-byte FIPS 205 public key.
func (pk *PublicKey) Bytes() []byte {
	raw := pk.rawBytes()
	if raw == nil {
		return nil
	}
	out := make([]byte, len(raw))
	copy(out, raw)
	return out
}

// Equal reports whether pk and x represent the same SLH-DSA public key.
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

// PrivateKey is a FIPS 205 SLH-DSA signing key implementing crypto.Signer and crypto.MessageSigner.
type PrivateKey struct {
	mu sync.RWMutex
	// +checklocks:mu
	destroyed bool
	params    Parameters
	// +checklocks:mu
	raw [maxSKSize]byte
	// +checklocks:mu
	rawLen int
	pub    *PublicKey
}

// GenerateKey generates a fresh random FIPS 205 SLH-DSA private key.
func GenerateKey(params Parameters) (*PrivateKey, error) {
	spec, err := params.spec()
	if err != nil {
		return nil, err
	}
	n := spec.n
	if n <= 0 || n > maxN {
		return nil, pqc.ErrInvalidKey
	}
	var seed [3 * maxN]byte
	seedSlice := seed[:3*n]
	_, _ = rand.Read(seedSlice)
	sk, err := NewPrivateKey(params, seedSlice)
	subtleext.ClearBytes(seed[:])
	return sk, err
}

// NewPrivateKey derives an SLH-DSA keypair deterministically from 3*n bytes (SK.seed || SK.prf || PK.seed).
func NewPrivateKey(params Parameters, seed []byte) (*PrivateKey, error) {
	spec, err := params.spec()
	if err != nil {
		return nil, err
	}
	n := spec.n
	if n <= 0 || n > maxN || len(seed) != 3*n {
		return nil, pqc.ErrInvalidKey
	}
	var skBuf [maxSKSize]byte
	pub := &PublicKey{params: params, rawLen: 2 * n}
	skSlice := skBuf[:4*n]
	pkSlice := pub.raw[:2*n]
	secretmem.Do(func() {
		keyGenInternal(spec, seed, skSlice, pkSlice)
	})
	sk := &PrivateKey{params: params, raw: skBuf, rawLen: 4 * n, pub: pub}
	subtleext.ClearBytes(skBuf[:])
	return sk, nil
}

// NewPrivateKeyFromExpanded loads a 4*n-byte FIPS 205 SLH-DSA private key (SK.seed || SK.prf || PK.seed || PK.root)
// and verifies PK.root consistency against SK.seed and PK.seed.
func NewPrivateKeyFromExpanded(params Parameters, encoding []byte) (*PrivateKey, error) {
	spec, err := params.spec()
	if err != nil {
		return nil, err
	}
	n := spec.n
	if n <= 0 || n > maxN || len(encoding) != 4*n {
		return nil, pqc.ErrInvalidKey
	}
	sk, err := NewPrivateKey(params, sliceRange(encoding, 0, 3*n))
	if err != nil {
		return nil, err
	}
	if subtle.ConstantTimeCompare(sliceRange(sk.pub.raw[:], n, 2*n), sliceRange(encoding, 3*n, 4*n)) != 1 {
		sk.Destroy()
		return nil, pqc.ErrInvalidKey
	}
	return sk, nil
}

// Parameters returns the SLH-DSA parameter set of sk.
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

// +checklocksread:sk.mu
func (sk *PrivateKey) rawBytesLocked() []byte {
	n := sk.rawLen
	if n <= 0 || n > len(sk.raw) {
		return nil
	}
	return sk.raw[:n]
}

// Seed returns a fresh copy of the 3*n-byte FIPS 205 seed (SK.seed || SK.prf || PK.seed).
func (sk *PrivateKey) Seed() ([]byte, error) {
	if sk == nil {
		return nil, pqc.ErrInvalidKey
	}
	spec, err := sk.params.spec()
	if err != nil {
		return nil, err
	}
	out := make([]byte, 3*spec.n)
	if err := sk.SeedTo(out); err != nil {
		return nil, err
	}
	return out, nil
}

// SeedTo writes the 3*n-byte FIPS 205 seed (SK.seed || SK.prf || PK.seed) into dst without allocating.
func (sk *PrivateKey) SeedTo(dst []byte) error {
	if sk == nil {
		return pqc.ErrInvalidKey
	}
	spec, err := sk.params.spec()
	if err != nil {
		return err
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed {
		return pqc.ErrKeyDestroyed
	}
	raw := sk.rawBytesLocked()
	seedLen := 3 * spec.n
	if raw == nil || seedLen <= 0 || seedLen > len(raw) {
		return pqc.ErrInvalidKey
	}
	if len(dst) != seedLen {
		return pqc.ErrShortBuffer
	}
	copy(dst, raw[:seedLen])
	return nil
}

// ExpandedBytes returns a fresh copy of the 4*n-byte FIPS 205 private key (SK.seed || SK.prf || PK.seed || PK.root).
func (sk *PrivateKey) ExpandedBytes() ([]byte, error) {
	if sk == nil {
		return nil, pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed {
		return nil, pqc.ErrKeyDestroyed
	}
	raw := sk.rawBytesLocked()
	if raw == nil {
		return nil, pqc.ErrInvalidKey
	}
	out := make([]byte, len(raw))
	copy(out, raw)
	return out, nil
}

type resolvedOpts struct {
	ctx string
	ph  pqc.PreHash
}

func resolveSignOptions(o *pqc.SignOptions) (resolvedOpts, error) {
	if o == nil {
		return resolvedOpts{}, nil
	}
	if o.ExternalMu {
		return resolvedOpts{}, pqc.ErrInvalidInput
	}
	ph, err := o.Validate()
	if err != nil {
		return resolvedOpts{}, err
	}
	if o.Hash != 0 && ph == pqc.PreHashNone {
		return resolvedOpts{}, pqc.ErrInvalidInput
	}
	return resolvedOpts{ctx: o.Context, ph: ph}, nil
}

func resolveOpts(opts crypto.SignerOpts) (resolvedOpts, error) {
	switch o := opts.(type) {
	case nil:
		return resolvedOpts{}, nil
	case *pqc.SignOptions:
		return resolveSignOptions(o)
	case crypto.Hash:
		ph, err := pqc.PreHashFromCryptoHash(o)
		if err != nil {
			return resolvedOpts{}, err
		}
		return resolvedOpts{ph: ph}, nil
	default:
		return resolvedOpts{}, pqc.ErrInvalidInput
	}
}

func buildDomainPrefix(dst *[2 + pqc.MaxContextLength + prehash.OIDSize]byte, ro resolvedOpts) ([]byte, error) {
	if len(ro.ctx) > pqc.MaxContextLength {
		return nil, pqc.ErrInvalidInput
	}
	if ro.ph == pqc.PreHashNone {
		dst[0] = 0x00
		dst[1] = byte(len(ro.ctx)) //nolint:gosec // validated <= 255
		copy(dst[2:], ro.ctx)
		return dst[:2+len(ro.ctx)], nil
	}
	oid, err := prehash.OID(ro.ph)
	if err != nil {
		return nil, err
	}
	dst[0] = 0x01
	dst[1] = byte(len(ro.ctx)) //nolint:gosec // validated <= 255
	copy(dst[2:], ro.ctx)
	copy(dst[2+len(ro.ctx):], oid[:])
	return dst[:2+len(ro.ctx)+prehash.OIDSize], nil
}

type slhSignReq struct {
	r             io.Reader
	input         []byte
	ro            resolvedOpts
	hashMsg       bool
	deterministic bool
}

// Sign implements crypto.Signer (hedged by default; digestOrMsg is a pre-computed digest in PreHash mode).
func (sk *PrivateKey) Sign(r io.Reader, digestOrMsg []byte, opts crypto.SignerOpts) ([]byte, error) {
	ro, err := resolveOpts(opts)
	if err != nil {
		return nil, err
	}
	return sk.signCore(slhSignReq{r: r, input: digestOrMsg, ro: ro})
}

// SignMessage implements crypto.MessageSigner (hedged by default; hashes msg internally in PreHash mode).
func (sk *PrivateKey) SignMessage(r io.Reader, msg []byte, opts crypto.SignerOpts) ([]byte, error) {
	ro, err := resolveOpts(opts)
	if err != nil {
		return nil, err
	}
	return sk.signCore(slhSignReq{r: r, input: msg, ro: ro, hashMsg: true})
}

// SignDeterministic produces a deterministic FIPS 205 signature (opt_rand = PK.seed).
func (sk *PrivateKey) SignDeterministic(msg []byte, opts crypto.SignerOpts) ([]byte, error) {
	ro, err := resolveOpts(opts)
	if err != nil {
		return nil, err
	}
	return sk.signCore(slhSignReq{input: msg, ro: ro, hashMsg: true, deterministic: true})
}

// +checklocksread:sk.mu
func (sk *PrivateKey) fillOptRandLocked(optSlice []byte, spec paramSpec, req slhSignReq) error {
	if req.deterministic {
		copy(optSlice, sliceRange(sk.raw[:], 2*spec.n, 3*spec.n))
		return nil
	}
	r := req.r
	if r == nil {
		r = rand.Reader
	}
	if _, err := io.ReadFull(r, optSlice); err != nil {
		return pqc.ErrInvalidInput
	}
	return nil
}

func (sk *PrivateKey) signCore(req slhSignReq) ([]byte, error) {
	if sk == nil {
		return nil, pqc.ErrInvalidKey
	}
	spec, err := sk.params.spec()
	if err != nil {
		return nil, err
	}
	var prefixBuf [2 + pqc.MaxContextLength + prehash.OIDSize]byte
	prefix, err := buildDomainPrefix(&prefixBuf, req.ro)
	if err != nil {
		return nil, err
	}
	var digestBuf [64]byte
	defer subtleext.ClearBytes(digestBuf[:])
	var payload []byte
	if req.ro.ph != pqc.PreHashNone && req.hashMsg {
		secretmem.Do(func() {
			payload, err = resolvePayload(&digestBuf, req.ro.ph, req.input, req.hashMsg)
		})
	} else {
		payload, err = resolvePayload(&digestBuf, req.ro.ph, req.input, req.hashMsg)
	}
	if err != nil {
		return nil, err
	}
	return sk.signPrepared(spec, req, prefix, payload)
}

func (sk *PrivateKey) signPrepared(spec paramSpec, req slhSignReq, prefix, payload []byte) ([]byte, error) {
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed {
		return nil, pqc.ErrKeyDestroyed
	}
	skRaw := sk.rawBytesLocked()
	n := spec.n
	if skRaw == nil || n <= 0 || n > maxN {
		return nil, pqc.ErrInvalidKey
	}
	var optRand [maxN]byte
	defer subtleext.ClearBytes(optRand[:])
	optSlice := optRand[:n]
	if err := sk.fillOptRandLocked(optSlice, spec, req); err != nil {
		return nil, err
	}
	sig := make([]byte, spec.sigSize)
	secretmem.Do(func() {
		signInternal(spec, slhSignArgs{sk: skRaw, optRand: optSlice, mPrefix: prefix, msg: payload}, sig)
		subtleext.ClearBytes(optRand[:])
	})
	return sig, nil
}

func resolvePayload(digestBuf *[64]byte, ph pqc.PreHash, input []byte, hashMsg bool) ([]byte, error) {
	if ph == pqc.PreHashNone {
		return input, nil
	}
	if hashMsg {
		return prehash.Sum(digestBuf, ph, input)
	}
	if len(input) != ph.DigestSize() {
		return nil, pqc.ErrInvalidInput
	}
	return input, nil
}

// Verify checks a FIPS 205 SLH-DSA signature (pure or HashSLH-DSA).
func Verify(pk *PublicKey, msg, sig []byte, opts *pqc.SignOptions) error {
	return verifyCore(slhVerifyReq{pk: pk, input: msg, sig: sig, opts: opts, hashMsg: true})
}

// VerifyDigest checks a HashSLH-DSA signature over a caller-computed digest.
func VerifyDigest(pk *PublicKey, digest, sig []byte, opts *pqc.SignOptions) error {
	if opts == nil || (opts.Hash == 0 && opts.PreHash == pqc.PreHashNone) {
		return pqc.ErrInvalidInput
	}
	return verifyCore(slhVerifyReq{pk: pk, input: digest, sig: sig, opts: opts})
}

type slhVerifyReq struct {
	pk      *PublicKey
	input   []byte
	sig     []byte
	opts    *pqc.SignOptions
	hashMsg bool
}

func verifyCore(req slhVerifyReq) error {
	if req.pk == nil || req.pk.rawLen == 0 {
		return pqc.ErrInvalidKey
	}
	spec, err := req.pk.params.spec()
	if err != nil {
		return err
	}
	ro, err := resolveOpts(req.opts)
	if err != nil {
		return err
	}
	var prefixBuf [2 + pqc.MaxContextLength + prehash.OIDSize]byte
	prefix, err := buildDomainPrefix(&prefixBuf, ro)
	if err != nil {
		return err
	}
	var digestBuf [64]byte
	payload, err := resolvePayload(&digestBuf, ro.ph, req.input, req.hashMsg)
	if err != nil {
		return err
	}
	rawPK := req.pk.rawBytes()
	if rawPK == nil || !verifyInternal(spec, rawPK, req.sig, [2][]byte{prefix, payload}) {
		return pqc.ErrInvalidSignature
	}
	return nil
}

// Destroy wipes private key material and marks sk unusable. Repeated calls are idempotent.
func (sk *PrivateKey) Destroy() {
	if sk == nil {
		return
	}
	sk.mu.Lock()
	defer sk.mu.Unlock()
	if sk.destroyed || sk.rawLen == 0 {
		return
	}
	subtleext.ClearBytes(sk.raw[:])
	sk.destroyed = true
}

// Equal compares two SLH-DSA private keys in constant time without lock-order deadlocks.
func (sk *PrivateKey) Equal(x crypto.PrivateKey) bool {
	other, ok := x.(*PrivateKey)
	if !ok || sk == nil || other == nil || sk.params != other.params {
		return false
	}
	if sk == other {
		return sk.isAlive()
	}
	var a, b [maxSKSize]byte
	nA, okA := sk.copySnapshot(&a)
	nB, okB := other.copySnapshot(&b)
	eq := okA && okB && nA == nB && subtle.ConstantTimeCompare(sliceRange(a[:], 0, nA), sliceRange(b[:], 0, nB)) == 1
	subtleext.ClearBytes(a[:])
	subtleext.ClearBytes(b[:])
	return eq
}

func (sk *PrivateKey) isAlive() bool {
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	return !sk.destroyed && sk.rawLen > 0
}

func (sk *PrivateKey) copySnapshot(dst *[maxSKSize]byte) (int, bool) {
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed {
		return 0, false
	}
	raw := sk.rawBytesLocked()
	if raw == nil {
		return 0, false
	}
	copy(dst[:], raw)
	return len(raw), true
}
