// Package uov implements an experimental clean-room v0 track of NIST Round 3
// Unbalanced Oil and Vinegar (UOV) compact pkc+skc multivariate signatures over GF(256) and GF(16).
//
// Secret-bearing keygen and signing compute paths use constant-time,
// hardware-division-free GF(16)/GF(256) arithmetic, full-m-column masked Gaussian
// elimination, and internal/secretmem.Do erasure wrappers.
package uov

import (
	"crypto"
	"crypto/sha3"
	"crypto/subtle"
	"encoding/binary"
	"io"
	"sync"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/policy"
	"gosuda.org/pqc/internal/secretmem"
	"gosuda.org/pqc/internal/signadapter"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/rng"
	"gosuda.org/pqc/sign/exp/internal/sigapi"
)

const (
	seedPKSize = 16
	seedSKSize = 32
	saltSize   = 16

	domExpandSK  = "gosuda.pqc.exp.uov.v1.expand.sk"
	domExpandPK  = "gosuda.pqc.exp.uov.v1.expand.pk"
	domMsgHash   = "gosuda.pqc.exp.uov.v1.msghash"
	domVinegar   = "gosuda.pqc.exp.uov.v1.vinegar"
	domSalt      = "gosuda.pqc.exp.uov.v1.salt"
	maxSignTries = 256
)

// Parameters identifies a UOV parameter set.
type Parameters struct {
	id   uint8
	name string
	gf16 bool
	n    int
	m    int
	v    int
}

func OVIp() Parameters { return Parameters{id: 1, name: "OV-Ip", gf16: false, n: 112, m: 44, v: 68} }

func OVIs() Parameters { return Parameters{id: 2, name: "OV-Is", gf16: true, n: 160, m: 64, v: 96} }

func OVIII() Parameters { return Parameters{id: 3, name: "OV-III", gf16: false, n: 184, m: 72, v: 112} }

func OVV() Parameters { return Parameters{id: 4, name: "OV-V", gf16: false, n: 244, m: 96, v: 148} }

func (p Parameters) coreSpec() uovParamSpec {
	return uovParamSpec{id: p.id, gf16: p.gf16, n: int32(p.n), m: int32(p.m), v: int32(p.v)} //nolint:gosec // bounded UOV dimensions
}

func (p Parameters) valid() bool { return validUOVSpec(p.coreSpec()) }
func (p Parameters) String() string {
	if !p.valid() {
		return "uov-invalid"
	}
	return p.name
}

func (p Parameters) packBytes(elems int) (int, bool) {
	return uovPackBytesCore(p.gf16, elems)
}

func (p Parameters) p3Elems() int { return uovUpperCount(p.m) * p.m }

// PublicKeySize returns the compact pkc public key size: seedPK(16B) || packed(P3).
func (p Parameters) PublicKeySize() int {
	lay, ok := computeUOVSizes(p.coreSpec())
	if !ok {
		return 0
	}
	return int(lay.pkSize)
}

// PrivateKeySize returns the compact skc 32-byte private seed length.
func (p Parameters) PrivateKeySize() int {
	lay, ok := computeUOVSizes(p.coreSpec())
	if !ok {
		return 0
	}
	return int(lay.skSize)
}

// SignatureSize returns the signature length: packed(s) || salt(16B).
func (p Parameters) SignatureSize() int {
	lay, ok := computeUOVSizes(p.coreSpec())
	if !ok {
		return 0
	}
	return int(lay.sigSize)
}

// Security returns the security metadata for p, or a zero value for invalid parameters.
func (p Parameters) Security() pqc.Security {
	var cat pqc.Category
	var bits int
	switch p.id {
	case 1, 2:
		cat = pqc.Category1
		bits = 128
	case 3:
		cat = pqc.Category3
		bits = 192
	case 4:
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
		Assumptions:   pqc.AssumptionMultivariate,
		Attrs:         pqc.AttrEUFCMA,
	}
}

func expandPublicParts(p Parameters, seedPK []byte) (p1, p2 []byte, ok bool) {
	lay, okL := computeUOVSizes(p.coreSpec())
	if !okL {
		return nil, nil, false
	}
	raw := make([]byte, int(lay.p1Bytes)+int(lay.p2Bytes))
	xof := sha3.NewSHAKE256()
	_, _ = xof.Write([]byte(domExpandPK))
	_, _ = xof.Write([]byte{p.id})
	_, _ = xof.Write(seedPK)
	_, _ = xof.Read(raw)
	p1, ok1 := unpackFieldVec(p.gf16, raw[:lay.p1Bytes], int(lay.p1Elems))
	p2, ok2 := unpackFieldVec(p.gf16, raw[lay.p1Bytes:], int(lay.p2Elems))
	if !ok1 || !ok2 {
		return nil, nil, false
	}
	return p1, p2, true
}

func expandSecretParts(p Parameters, seedSK []byte) (seedPK, oilMat []byte, ok bool) {
	oLen := p.v * p.m
	oBytes, okB := p.packBytes(oLen)
	if !okB {
		return nil, nil, false
	}
	raw := make([]byte, seedPKSize+oBytes)
	defer clearBytes(raw)
	xof := sha3.NewSHAKE256()
	defer xof.Reset()
	_, _ = xof.Write([]byte(domExpandSK))
	_, _ = xof.Write([]byte{p.id})
	_, _ = xof.Write(seedSK)
	_, _ = xof.Read(raw)
	seedPK = append([]byte(nil), raw[:seedPKSize]...)
	oilMat, ok = unpackFieldVec(p.gf16, raw[seedPKSize:], oLen)
	if !ok {
		return nil, nil, false
	}
	return seedPK, oilMat, true
}

// evalPublicMap evaluates P(x, y) = x^T P1 x + x^T P2 y + y^T P3 y in GF(q)^m.
func (pk *PublicKey) evalPublicMap(s []byte) ([]byte, bool) {
	p := pk.params
	v, m := p.v, p.m
	x, y := s[:v], s[v:]
	out, ok1 := evalUpperQuad(p, v, pk.p1, x)
	if !ok1 {
		return nil, false
	}
	for i := range v {
		for j := range m {
			base := (i*m + j) * m
			mulAddSlice(p, out, pk.p2[base:base+m], p.mul(x[i], y[j]))
		}
	}
	p3Part, ok3 := evalUpperQuad(p, m, pk.p3, y)
	if !ok3 {
		return nil, false
	}
	for eq := range m {
		out[eq] ^= p3Part[eq]
	}
	return out, true
}

func (pk *PublicKey) hashTarget(ctxStr string, msg, salt []byte) ([]byte, bool) {
	p := pk.params
	mBytes, okB := p.packBytes(p.m)
	if !okB {
		return nil, false
	}
	raw := make([]byte, mBytes)
	xof := sha3.NewSHAKE256()
	_, _ = xof.Write([]byte(domMsgHash))
	_, _ = xof.Write([]byte{p.id, byte(len(ctxStr))}) //nolint:gosec // context length validated <= 255
	_, _ = xof.Write([]byte(ctxStr))
	_, _ = xof.Write(pk.pkDigest[:])
	_, _ = xof.Write(salt)
	_, _ = xof.Write(msg)
	_, _ = xof.Read(raw)
	return unpackFieldVec(p.gf16, raw, p.m)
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

// PublicKey is an immutable compact UOV verification key.
type PublicKey struct {
	params   Parameters
	raw      []byte
	pkDigest [32]byte
	p1       []byte
	p2       []byte
	p3       []byte
}

// ImportPublicKey parses a raw UOV public key for p and copies its encoding.
func (p Parameters) ImportPublicKey(encoded []byte) (*PublicKey, error) {
	if !p.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	if len(encoded) != p.PublicKeySize() {
		return nil, pqc.ErrInvalidKey
	}
	cp := append([]byte(nil), encoded...)
	p1, p2, ok1 := expandPublicParts(p, cp[:seedPKSize])
	p3, ok3 := unpackFieldVec(p.gf16, cp[seedPKSize:], p.p3Elems())
	if !ok1 || !ok3 {
		return nil, pqc.ErrInvalidKey
	}
	return &PublicKey{
		params:   p,
		raw:      cp,
		pkDigest: sha3.Sum256(cp),
		p1:       p1,
		p2:       p2,
		p3:       p3,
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

// PrivateKey is a UOV signing key. Use AsSigner to borrow it as a standard signer.
type PrivateKey struct {
	mu sync.RWMutex
	// +checklocks:mu
	destroyed bool
	params    Parameters
	pub       *PublicKey // zeroize:public
	// +checklocks:mu
	seed [seedSKSize]byte
	// +checklocks:mu
	oil []byte
	// +checklocks:mu
	f2 []byte
}

// GenerateKey generates a UOV keypair with crypto/rand.
func GenerateKey(p Parameters) (*PrivateKey, error) {
	return generateKey(p, nil)
}

// GenerateKeyWithRNG generates a UOV keypair with the required provider.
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
	var raw [seedSKSize]byte
	defer clearBytes(raw[:])
	if err := sigapi.Fill(provider, raw[:]); err != nil {
		return nil, err
	}
	return p.ImportSeed(raw[:])
}

// ImportSeed constructs a UOV key from a seed for p.
func (p Parameters) ImportSeed(seed []byte) (*PrivateKey, error) {
	lay, ok := computeUOVSizes(p.coreSpec())
	if !ok {
		return nil, pqc.ErrUnsupportedSuite
	}
	if len(seed) != int(lay.skSize) {
		return nil, pqc.ErrInvalidKey
	}
	var seedPK, oil, p1, p2, f2, p3, pkRaw []byte
	var keyOK bool
	secretmem.Do(func() {
		var okS, okP, okF, okPack bool
		seedPK, oil, okS = expandSecretParts(p, seed)
		if !okS {
			return
		}
		p1, p2, okP = expandPublicParts(p, seedPK)
		if !okP {
			clearBytes(oil)
			return
		}
		f2, p3, okF = computeF2AndP3(p, p1, p2, oil)
		if !okF {
			clearBytes(oil)
			return
		}
		var packedP3 []byte
		packedP3, okPack = packFieldVec(p.gf16, p3)
		if !okPack {
			clearBytes(oil)
			clearBytes(f2)
			return
		}
		pkRaw = make([]byte, 0, lay.pkSize)
		pkRaw = append(pkRaw, seedPK...)
		pkRaw = append(pkRaw, packedP3...)
		keyOK = true
	})
	if !keyOK {
		return nil, pqc.ErrInvalidKey
	}
	pub := &PublicKey{
		params:   p,
		raw:      pkRaw,
		pkDigest: sha3.Sum256(pkRaw),
		p1:       p1,
		p2:       p2,
		p3:       p3,
	}
	sk := &PrivateKey{params: p, pub: pub, oil: oil, f2: f2}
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

// ExportSeed returns a caller-owned copy of the UOV seed.
func (sk *PrivateKey) ExportSeed() ([]byte, error) {
	out := make([]byte, seedSKSize)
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
	pqc.ClearBytes(sk.oil)
	pqc.ClearBytes(sk.f2)
	sk.oil = nil
	sk.f2 = nil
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
	var a, b [seedSKSize]byte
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
	if len(opts.Context) > pqc.MaxContextLength {
		return nil, pqc.ErrContextTooLong
	}
	var salt [saltSize]byte
	defer clearBytes(salt[:])
	if err := sigapi.Fill(opts.RNG, salt[:]); err != nil {
		return nil, err
	}
	return sk.signCore(msg, opts.Context, &salt)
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
	if len(opts.Context) > pqc.MaxContextLength {
		return nil, pqc.ErrContextTooLong
	}
	return sk.signCore(msg, opts.Context, nil)
}

// AsSigner borrows sk as a crypto.MessageSigner. UOV does not support prehashing.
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

func (sk *PrivateKey) signCore(msg []byte, ctxStr string, saltInput *[saltSize]byte) ([]byte, error) {
	if sk == nil || sk.pub == nil {
		return nil, pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if err := sk.checkLiveLocked(); err != nil {
		return nil, err
	}
	var salt [saltSize]byte
	if saltInput != nil {
		salt = *saltInput
	} else {
		sk.deriveSaltLocked(&salt, ctxStr, msg)
	}
	defer clearBytes(salt[:])
	var err error
	pub := sk.pub
	skey := uovSignKey{
		params: sk.params,
		p1:     sk.pub.p1,
		seed:   sk.seed,
		oil:    sk.oil,
		f2:     sk.f2,
	}
	defer clearBytes(skey.seed[:])
	var sig []byte
	secretmem.Do(func() {
		target, ok := pub.hashTarget(ctxStr, msg, salt[:])
		if !ok {
			err = pqc.ErrInvalidSignature
			return
		}
		sig, err = skey.solveAndPack(target, salt)
	})
	return sig, err
}

// +checklocksread:sk.mu
func (sk *PrivateKey) deriveSaltLocked(salt *[saltSize]byte, ctxStr string, msg []byte) {
	paramID := sk.params.id
	seed := sk.seed
	defer clearBytes(seed[:])
	secretmem.Do(func() {
		xof := sha3.NewSHAKE256()
		defer xof.Reset()
		_, _ = xof.Write([]byte(domSalt))
		_, _ = xof.Write([]byte{paramID, byte(len(ctxStr))}) //nolint:gosec // context length validated <= 255
		_, _ = xof.Write([]byte(ctxStr))
		_, _ = xof.Write(seed[:])
		_, _ = xof.Write(msg)
		_, _ = xof.Read(salt[:])
	})
}

type uovSignKey struct {
	params Parameters
	p1     []byte
	seed   [seedSKSize]byte
	oil    []byte
	f2     []byte
}

func (sk *uovSignKey) trySignAttempt(ctr uint32, vBuf, target []byte, salt [saltSize]byte) (sig []byte, done bool, err error) {
	p := sk.params
	v, m := p.v, p.m
	var cBuf [4]byte
	binary.BigEndian.PutUint32(cBuf[:], ctr)
	xof := sha3.NewSHAKE256()
	_, _ = xof.Write([]byte(domVinegar))
	_, _ = xof.Write([]byte{p.id})
	_, _ = xof.Write(sk.seed[:])
	_, _ = xof.Write(target)
	_, _ = xof.Write(salt[:])
	_, _ = xof.Write(cBuf[:])
	_, _ = xof.Read(vBuf)
	xof.Reset()

	vVec, okU := unpackFieldVec(p.gf16, vBuf, v)
	if !okU {
		return nil, false, pqc.ErrInvalidSignature
	}
	defer clearBytes(vVec)
	y, fullRank, okS := sk.trySolveVinegar(vVec, target)
	if !okS {
		return nil, false, pqc.ErrInvalidSignature
	}
	if !fullRank {
		return nil, false, nil
	}
	defer clearBytes(y)
	s := make([]byte, p.n)
	defer clearBytes(s)
	copy(s[:v], vVec)
	for i := range v {
		for j := range m {
			s[i] ^= p.mul(sk.oil[i*m+j], y[j])
		}
	}
	copy(s[v:], y)
	packed, okP := packFieldVec(p.gf16, s)
	if !okP {
		return nil, false, pqc.ErrInvalidSignature
	}
	return append(packed, salt[:]...), true, nil
}

func (sk *uovSignKey) solveAndPack(target []byte, salt [saltSize]byte) ([]byte, error) {
	vBytes, okB := sk.params.packBytes(sk.params.v)
	if !okB {
		return nil, pqc.ErrInvalidSignature
	}
	vBuf := make([]byte, vBytes)
	defer clearBytes(vBuf)

	for ctr := range uint32(maxSignTries) {
		sig, done, err := sk.trySignAttempt(ctr, vBuf, target, salt)
		if err != nil {
			return nil, err
		}
		if done {
			return sig, nil
		}
	}
	return nil, pqc.ErrInvalidSignature
}

func (sk *uovSignKey) trySolveVinegar(vVec, target []byte) (sol []byte, fullRank, ok bool) {
	p := sk.params
	v, m := p.v, p.m
	rhs, okP1 := evalP1Only(p, sk.p1, vVec)
	if !okP1 {
		return nil, false, false
	}
	defer clearBytes(rhs)
	for eq := range m {
		rhs[eq] ^= target[eq]
	}
	lin := make([]byte, m*m)
	defer clearBytes(lin)
	for i := range v {
		vi := vVec[i]
		for j := range m {
			fBase := (i*m + j) * m
			for eq := range m {
				lin[eq*m+j] ^= p.mul(vi, sk.f2[fBase+eq])
			}
		}
	}
	return solveLinearSystem(p, lin, rhs)
}

func (pk *PublicKey) verifySigBody(ctxStr string, msg, sig []byte, split int) error {
	sVec, okS := unpackFieldVec(pk.params.gf16, sig[:split], pk.params.n)
	want, okW := pk.hashTarget(ctxStr, msg, sig[split:])
	if !okS || !okW {
		return pqc.ErrInvalidSignature
	}
	got, okG := pk.evalPublicMap(sVec)
	if !okG || subtle.ConstantTimeCompare(got, want) != 1 {
		return pqc.ErrInvalidSignature
	}
	return nil
}

// Verify checks a UOV signature against msg with an empty context.
func (pk *PublicKey) Verify(msg, sig []byte) error {
	return pk.VerifyContext(msg, sig, "")
}

// VerifyContext verifies sig against msg and the exact context used when signing.
func (pk *PublicKey) VerifyContext(msg, sig []byte, ctxStr string) error {
	if pk == nil || len(pk.raw) == 0 {
		return pqc.ErrInvalidKey
	}
	if len(ctxStr) > pqc.MaxContextLength {
		return pqc.ErrContextTooLong
	}
	split, ok := uovVerifyInputsValid(pk.params.coreSpec(), len(pk.raw), len(sig), len(ctxStr))
	if !ok {
		return pqc.ErrInvalidSignature
	}
	return pk.verifySigBody(ctxStr, msg, sig, split)
}

//go:noinline
func clearBytes(b []byte) {
	subtleext.ClearBytes(b)
}
