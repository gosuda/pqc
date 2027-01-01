// Package fndsa implements an experimental clean-room v0 track of FIPS 206 / FN-DSA
// (Falcon) NTRU lattice signatures over Z_12289[x]/(x^N + 1) for N = 512 and N = 1024.
//
// Pure-integer mod-12289 NTT arithmetic and norm verification are delegated to
// constant-time, hardware-division-free sign/exp/internal/fndsaint, and keygen/sign
// compute cores execute under internal/secretmem.Do. Floating-point FFT,
// NTRU tower key generation, discrete Gaussian ffSampling, and Golomb-Rice
// compEncode remain documented experimental non-constant-time paths.
package fndsa

import (
	"crypto"
	"crypto/sha3"
	"crypto/subtle"
	"encoding/binary"
	"io"
	"math"
	"runtime"
	"sync"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/policy"
	"gosuda.org/pqc/internal/secretmem"
	"gosuda.org/pqc/internal/signadapter"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/rng"
	"gosuda.org/pqc/sign/exp/internal/fndsaint"
	"gosuda.org/pqc/sign/exp/internal/sigapi"
)

const (
	seedSize  = 48
	nonceSize = 40

	domKeygen    = "gosuda.pqc.exp.fndsa.v1.keygen"
	domHashPoint = "gosuda.pqc.exp.fndsa.v1.hash"
	domSignSeed  = "gosuda.pqc.exp.fndsa.v1.sign"
	domNonce     = "gosuda.pqc.exp.fndsa.v1.nonce"
	maxSignTries = 64
)

// Parameters identifies an FN-DSA parameter set (FN-DSA-512 or FN-DSA-1024).
type Parameters struct {
	id      uint8
	name    string
	logn    uint8
	sigSize int
	beta2   uint64
	sigma   float64
}

func FNDSA512() Parameters {
	return Parameters{
		id: 1, name: "FN-DSA-512", logn: 9, sigSize: 666,
		beta2: 34034726, sigma: 165.7366171829776,
	}
}

func FNDSA1024() Parameters {
	return Parameters{
		id: 2, name: "FN-DSA-1024", logn: 10, sigSize: 1280,
		beta2: 70265242, sigma: 168.38857144654395,
	}
}

func (p Parameters) coreSpec() fndsaParamSpec {
	var deg int32
	if p.logn == fndsaLogN512 || p.logn == fndsaLogN1024 {
		deg = int32(1) << p.logn
	}
	var pkSize int32
	if deg > 0 {
		pkSize = 1 + (deg*14)/8
	}
	return fndsaParamSpec{
		id:      p.id,
		logn:    p.logn,
		degree:  deg,
		pkSize:  pkSize,
		sigSize: int32(p.sigSize), //nolint:gosec // sigSize in {666, 1280}
		beta2:   p.beta2,
	}
}

func (p Parameters) valid() bool { return validFNDSASpec(p.coreSpec()) }
func (p Parameters) String() string {
	if !p.valid() {
		return "fndsa-invalid"
	}
	return p.name
}
func (p Parameters) degree() int { return 1 << p.logn }

// PublicKeySize returns 897 bytes (FN-DSA-512) or 1793 bytes (FN-DSA-1024).
func (p Parameters) PublicKeySize() int {
	sz, ok := computeFNDSAPublicKeySize(p.coreSpec())
	if !ok {
		return 0
	}
	return sz
}

// PrivateKeySize returns the 48-byte seed size.
func (p Parameters) PrivateKeySize() int {
	if !p.valid() {
		return 0
	}
	return seedSize
}

// SignatureSize returns 666 bytes (FN-DSA-512) or 1280 bytes (FN-DSA-1024).
func (p Parameters) SignatureSize() int {
	lay, ok := computeFNDSASigLayout(p.coreSpec())
	if !ok {
		return 0
	}
	return int(lay.totalLen)
}

// Security returns the security metadata for p, or a zero value for invalid parameters.
func (p Parameters) Security() pqc.Security {
	var cat pqc.Category
	var bits int
	switch p.id {
	case 1:
		cat = pqc.Category1
		bits = 128
	case 2:
		cat = pqc.Category5
		bits = 256
	default:
		return pqc.Security{}
	}
	return pqc.Security{
		Category:      cat,
		IND:           pqc.INDNone,
		Reject:        pqc.RejectExplicit,
		ClassicalBits: bits,
		ConstantTime:  false,
		FIPS:          pqc.FIPSNone,
		Status:        pqc.StatusExperimental,
		Assumptions:   pqc.AssumptionStructuredLattice,
		Attrs:         pqc.AttrEUFCMA,
	}
}

// Support reports which key creation operations use the local implementation.
// It does not evaluate caller-supplied entropy or report FIPS approval.
func (p Parameters) Support(op pqc.Operation) pqc.OperationSupport {
	if !p.valid() {
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
	switch op {
	case pqc.OpGenerateKey, pqc.OpImportPublicKey, pqc.OpImportSeed:
		return policy.Allow(pqc.BackendLocal)
	default:
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
}

// PublicKey is an immutable FN-DSA verification key.
type PublicKey struct {
	params   Parameters
	raw      []byte
	pkDigest [32]byte
	h        []uint16
}

// ImportPublicKey parses a raw FN-DSA public key for p and copies its encoding.
func (p Parameters) ImportPublicKey(encoded []byte) (*PublicKey, error) {
	if !p.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	h, ok := unpackPublicKey(p, encoded)
	if !ok {
		return nil, pqc.ErrInvalidKey
	}
	cp := append([]byte(nil), encoded...)
	return &PublicKey{
		params:   p,
		raw:      cp,
		pkDigest: sha3.Sum256(cp),
		h:        h,
	}, nil
}

// Parameters returns the public key parameter set.
func (pk *PublicKey) Parameters() Parameters {
	if pk == nil {
		return Parameters{}
	}
	return pk.params
}

// ExportRaw returns a caller-owned copy of the raw public key.
func (pk *PublicKey) ExportRaw() ([]byte, error) {
	if pk == nil || len(pk.raw) == 0 {
		return nil, pqc.ErrInvalidKey
	}
	return append([]byte(nil), pk.raw...), nil
}

// Support reports whether pk can export or verify using the local implementation.
func (pk *PublicKey) Support(op pqc.Operation) pqc.OperationSupport {
	if pk == nil || len(pk.raw) == 0 {
		return policy.Deny(pqc.ErrInvalidKey)
	}
	switch op {
	case pqc.OpExportRaw, pqc.OpVerify:
		return policy.Allow(pqc.BackendLocal)
	default:
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
}

// Equal reports whether x is the same public key.
func (pk *PublicKey) Equal(x crypto.PublicKey) bool {
	other, ok := x.(*PublicKey)
	if !ok || pk == nil || other == nil || !pk.params.valid() || pk.params != other.params || len(pk.raw) == 0 || len(other.raw) == 0 {
		return false
	}
	return subtle.ConstantTimeCompare(pk.raw, other.raw) == 1
}

// PrivateKey is a FN-DSA signing key. Use AsSigner to borrow it as a standard signer.
type PrivateKey struct {
	mu sync.RWMutex
	// +checklocks:mu
	destroyed bool
	params    Parameters
	pub       *PublicKey // zeroize:public
	// +checklocks:mu
	seed [seedSize]byte
	// +checklocks:mu
	basis basisFFT
	// +checklocks:mu
	tree *ldlTree
}

// GenerateKey generates a FN-DSA keypair with crypto/rand.
func GenerateKey(p Parameters) (*PrivateKey, error) {
	return generateKey(p, nil)
}

// GenerateKeyWithRNG generates a FN-DSA keypair with the required provider.
func GenerateKeyWithRNG(p Parameters, provider rng.Provider) (*PrivateKey, error) {
	if provider == nil {
		return nil, pqc.ErrInvalidInput
	}
	return generateKey(p, provider)
}

func generateKey(p Parameters, provider rng.Provider) (*PrivateKey, error) {
	if !p.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	var raw [seedSize]byte
	defer clearBytes(raw[:])
	if err := sigapi.Fill(provider, raw[:]); err != nil {
		return nil, err
	}
	return p.ImportSeed(raw[:])
}

// ImportSeed constructs a FN-DSA key from a seed for p.
func (p Parameters) ImportSeed(seed []byte) (*PrivateKey, error) {
	if !p.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	if !validFNDSASeedLen(len(seed)) {
		return nil, pqc.ErrInvalidKey
	}
	var (
		basis basisFFT
		tree  *ldlTree
		h     []uint16
		pkRaw []byte
		ok    bool
	)
	secretmem.Do(func() {
		var f, g, bigF, bigG []int8
		f, g, bigF, bigG, h, ok = solveNTRUBasis(p.logn, seed)
		if !ok {
			return
		}
		basis = buildBasisFFT(f, g, bigF, bigG)
		clearInt8(f)
		clearInt8(g)
		clearInt8(bigF)
		clearInt8(bigG)
		tree = buildLDLTree(basis, p.sigma)
		pkRaw = packPublicKey(h, p.logn)
	})
	if !ok || pkRaw == nil {
		return nil, pqc.ErrInvalidKey
	}
	pub := &PublicKey{
		params:   p,
		raw:      pkRaw,
		pkDigest: sha3.Sum256(pkRaw),
		h:        h,
	}
	sk := &PrivateKey{
		params: p, pub: pub,
		basis: basis, tree: tree,
	}
	copy(sk.seed[:], seed)
	return sk, nil
}

// Parameters returns the private key parameter set.
func (sk *PrivateKey) Parameters() Parameters {
	if sk == nil {
		return Parameters{}
	}
	return sk.params
}

// PublicKey returns the immutable verification key, even after Destroy.
func (sk *PrivateKey) PublicKey() *PublicKey {
	if sk == nil {
		return nil
	}
	return sk.pub
}

// Public returns the verification key as a crypto.PublicKey.
func (sk *PrivateKey) Public() crypto.PublicKey {
	if sk == nil || sk.pub == nil {
		return nil
	}
	return sk.pub
}

// ExportSeed returns a caller-owned copy of the FN-DSA seed.
func (sk *PrivateKey) ExportSeed() ([]byte, error) {
	out := make([]byte, seedSize)
	if err := sk.copySeed(out); err != nil {
		return nil, err
	}
	return out, nil
}

// Destroy erases the private key and prevents further signing or seed export.
func (sk *PrivateKey) Destroy() {
	if sk == nil {
		return
	}
	sk.mu.Lock()
	defer sk.mu.Unlock()
	if sk.destroyed || sk.pub == nil {
		return
	}
	pqc.ClearBytes(sk.seed[:])
	clearComplex128(sk.basis.b00)
	clearComplex128(sk.basis.b01)
	clearComplex128(sk.basis.b10)
	clearComplex128(sk.basis.b11)
	sk.basis = basisFFT{}
	wipeLDLTree(sk.tree)
	sk.tree = nil
	sk.destroyed = true
}

func (sk *PrivateKey) sameParams(other *PrivateKey) bool {
	return sk != nil && other != nil && sk.params.valid() && sk.params == other.params
}

// Equal reports whether x is a live key with the same parameters and seed.
func (sk *PrivateKey) Equal(x crypto.PrivateKey) bool {
	other, ok := x.(*PrivateKey)
	if !ok || !sk.sameParams(other) {
		return false
	}
	if sk == other {
		sk.mu.RLock()
		alive := !sk.destroyed && sk.pub != nil
		sk.mu.RUnlock()
		return alive
	}
	var a, b [seedSize]byte
	errA := sk.copySeed(a[:])
	errB := other.copySeed(b[:])
	eq := errA == nil && errB == nil && subtle.ConstantTimeCompare(a[:], b[:]) == 1
	clearBytes(a[:])
	clearBytes(b[:])
	return eq
}

func (sk *PrivateKey) copySeed(dst []byte) error {
	if sk == nil || sk.pub == nil {
		return pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if err := sk.checkLiveLocked(); err != nil {
		return err
	}
	copy(dst, sk.seed[:])
	return nil
}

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
	if !validFNDSAContextLen(len(opts.Context)) {
		return nil, pqc.ErrContextTooLong
	}
	var nonce [nonceSize]byte
	defer clearBytes(nonce[:])
	if err := sigapi.Fill(opts.RNG, nonce[:]); err != nil {
		return nil, err
	}
	return sk.signCore(msg, opts.Context, &nonce)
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
	if !validFNDSAContextLen(len(opts.Context)) {
		return nil, pqc.ErrContextTooLong
	}
	return sk.signCore(msg, opts.Context, nil)
}

// AsSigner borrows sk as a crypto.MessageSigner. FN-DSA does not support prehashing.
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

func (sk *PrivateKey) signCore(msg []byte, ctxStr string, nonceInput *[nonceSize]byte) ([]byte, error) {
	if sk == nil || sk.pub == nil {
		return nil, pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if err := sk.checkLiveLocked(); err != nil {
		return nil, err
	}
	var nonce [nonceSize]byte
	if nonceInput != nil {
		nonce = *nonceInput
	} else {
		sk.deriveNonceLocked(&nonce, ctxStr, msg)
	}
	defer clearBytes(nonce[:])
	var err error
	pub := sk.pub
	skey := fndsaSignKey{
		params: sk.params,
		seed:   sk.seed,
		basis:  sk.basis,
		tree:   sk.tree,
	}
	defer clearBytes(skey.seed[:])
	var sig []byte
	secretmem.Do(func() {
		c := pub.hashToPoint(nonce[:], ctxStr, msg)
		sig, err = skey.sampleAndEncode(c, nonce)
	})
	return sig, err
}

// +checklocksread:sk.mu
func (sk *PrivateKey) deriveNonceLocked(nonce *[nonceSize]byte, ctxStr string, msg []byte) {
	paramID := sk.params.id
	seed := sk.seed
	defer clearBytes(seed[:])
	secretmem.Do(func() {
		xof := sha3.NewSHAKE256()
		defer xof.Reset()
		_, _ = xof.Write([]byte(domNonce))
		_, _ = xof.Write([]byte{paramID, byte(len(ctxStr))}) //nolint:gosec // bounded <= 255
		_, _ = xof.Write([]byte(ctxStr))
		_, _ = xof.Write(seed[:])
		_, _ = xof.Write(msg)
		_, _ = xof.Read(nonce[:])
	})
}

type fndsaSignKey struct {
	params Parameters
	seed   [seedSize]byte
	basis  basisFFT
	tree   *ldlTree
}

func encodePointBytes(c []uint16) []byte {
	out := make([]byte, 2*len(c))
	for i, ci := range c {
		binary.BigEndian.PutUint16(out[2*i:2*i+2], ci)
	}
	return out
}

func (sk *fndsaSignKey) targetBasisFFT(c []uint16) (t0, t1 []complex128) {
	n := len(c)
	cFloat := make([]float64, n)
	for i := range n {
		cFloat[i] = float64(c[i])
	}
	cHat := fftReal(cFloat)
	invQ := complex(1.0/float64(fndsaint.Q), 0)
	t0 = make([]complex128, n/2)
	t1 = make([]complex128, n/2)
	for i := range n / 2 {
		t0[i] = sk.basis.b11[i] * cHat[i] * invQ
		t1[i] = -sk.basis.b01[i] * cHat[i] * invQ
	}
	return t0, t1
}

func (sk *fndsaSignKey) sampleAndEncode(c []uint16, nonce [nonceSize]byte) ([]byte, error) {
	p := sk.params
	lay, ok := computeFNDSASigLayout(p.coreSpec())
	if !ok {
		return nil, pqc.ErrInvalidKey
	}
	n := p.degree()
	t0, t1 := sk.targetBasisFFT(c)
	defer clearComplex128(t0)
	defer clearComplex128(t1)
	cBytes := encodePointBytes(c)
	compLen := int(lay.compLen)

	for ctr := range uint32(maxSignTries) {
		var cBuf [4]byte
		binary.BigEndian.PutUint32(cBuf[:], ctr)
		xof := sha3.NewSHAKE256()
		_, _ = xof.Write([]byte(domSignSeed))
		_, _ = xof.Write(sk.seed[:])
		_, _ = xof.Write(nonce[:])
		_, _ = xof.Write(cBytes)
		_, _ = xof.Write(cBuf[:])

		z0, z1 := ffSampling(t0, t1, sk.tree, &samplerRNG{xof: xof})
		xof.Reset()
		d0, d1 := fftSub(t0, z0), fftSub(t1, z1)
		s1F := ifftReal(fftAdd(fftMul(d0, sk.basis.b00), fftMul(d1, sk.basis.b10)))
		s2F := ifftReal(fftAdd(fftMul(d0, sk.basis.b01), fftMul(d1, sk.basis.b11)))

		s2 := make([]int16, n)
		var normSq uint64
		for i := range n {
			v1, v2 := int64(math.Round(s1F[i])), int64(math.Round(s2F[i]))
			normSq += uint64(v1*v1 + v2*v2) //nolint:gosec // sum of squares >= 0
			s2[i] = int16(v2)               //nolint:gosec // checked by beta2 and compEncode
		}
		clearComplex128(z0)
		clearComplex128(z1)
		clearComplex128(d0)
		clearComplex128(d1)
		clearFloatSlice(s1F)
		clearFloatSlice(s2F)
		if normSq > p.beta2 {
			clearInt16Slice(s2)
			continue
		}
		comp, ok := compEncode(s2, compLen)
		clearInt16Slice(s2)
		if !ok {
			continue
		}
		sig := make([]byte, lay.totalLen)
		sig[0] = lay.headerByte
		copy(sig[lay.nonceOff:lay.nonceEnd], nonce[:])
		copy(sig[lay.compOff:], comp)
		return sig, nil
	}
	return nil, pqc.ErrInvalidSignature
}

//go:noinline
func clearFloatSlice(s []float64) {
	for i := range s {
		s[i] = 0
	}
	runtime.KeepAlive(s)
}

//go:noinline
func clearInt16Slice(s []int16) {
	subtleext.ClearI16(s)
}

// Verify checks a padded FN-DSA signature against msg with an empty context.
func (pk *PublicKey) Verify(msg, sig []byte) error {
	return pk.VerifyContext(msg, sig, "")
}

// VerifyContext verifies sig against msg and the exact context used when signing.
func (pk *PublicKey) VerifyContext(msg, sig []byte, ctxStr string) error {
	if pk == nil || len(pk.raw) == 0 {
		return pqc.ErrInvalidKey
	}
	if !validFNDSAContextLen(len(ctxStr)) {
		return pqc.ErrContextTooLong
	}
	compOff, _, ok := validateFNDSASigHeader(pk.params.coreSpec(), sig)
	if !ok {
		return pqc.ErrInvalidSignature
	}
	p := pk.params
	nonce := sig[1:compOff]
	s2, ok := compDecode(sig[compOff:], p.degree())
	if !ok {
		return pqc.ErrInvalidSignature
	}
	c := pk.hashToPoint(nonce, ctxStr, msg)
	s2Mod := make([]uint16, p.degree())
	for i, v := range s2 {
		s2Mod[i] = fndsaint.ModQ(int32(v))
	}
	prod := fndsaint.PolyMulModQ(s2Mod, pk.h, p.logn)
	if !fndsaint.VerifyNormBound(c, prod, s2, p.beta2) {
		return pqc.ErrInvalidSignature
	}
	return nil
}

//go:noinline
func clearBytes(b []byte) {
	subtleext.ClearBytes(b)
}

//go:noinline
func clearInt8(b []int8) {
	for i := range b {
		b[i] = 0
	}
	runtime.KeepAlive(b)
}

//go:noinline
func clearComplex128(s []complex128) {
	for i := range s {
		s[i] = 0
	}
	runtime.KeepAlive(s)
}

//go:noinline
func wipeLDLTree(t *ldlTree) {
	if t == nil {
		return
	}
	clearComplex128(t.l10)
	t.l10 = nil
	t.sigma = 0
	wipeLDLTree(t.left)
	wipeLDLTree(t.right)
	t.left = nil
	t.right = nil
	runtime.KeepAlive(t)
}
