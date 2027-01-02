// Package mayo implements an experimental clean-room v0 track of NIST Round 3
// MAYO whipped UOV multivariate signatures over GF(16).
//
// Secret-bearing keygen and signing compute paths use constant-time,
// hardware-division-free GF(16) arithmetic, masked RREF elimination, and
// internal/secretmem.Do erasure wrappers.
package mayo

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
	saltSize   = 24

	domExpandSK  = "gosuda.pqc.exp.mayo.v1.expand.sk"
	domExpandPK  = "gosuda.pqc.exp.mayo.v1.expand.pk"
	domMsgHash   = "gosuda.pqc.exp.mayo.v1.msghash"
	domVinegar   = "gosuda.pqc.exp.mayo.v1.vinegar"
	domSalt      = "gosuda.pqc.exp.mayo.v1.salt"
	maxSignTries = 256
)

// Parameters identifies a MAYO parameter set over GF(16).
type Parameters struct {
	id   uint8
	name string
	n    int
	m    int
	o    int
	k    int
	tail [4]byte // coefficients of f(z) - z^m: c0 + c1*z + c2*z^2 + c3*z^3 in GF(16)
}

func MAYO1() Parameters {
	return Parameters{id: 1, name: "MAYO-1", n: 88, m: 80, o: 8, k: 10, tail: [4]byte{8, 2, 0, 1}}
}

func MAYO2() Parameters {
	return Parameters{id: 2, name: "MAYO-2", n: 86, m: 64, o: 13, k: 5, tail: [4]byte{8, 1, 0, 1}}
}

func MAYO3() Parameters {
	return Parameters{id: 3, name: "MAYO-3", n: 118, m: 108, o: 10, k: 11, tail: [4]byte{8, 1, 1, 0}}
}

func MAYO5() Parameters {
	return Parameters{id: 4, name: "MAYO-5", n: 154, m: 142, o: 12, k: 12, tail: [4]byte{8, 1, 1, 0}}
}

func (p Parameters) coreSpec() mayoParamSpec {
	return mayoParamSpec{id: p.id, n: int32(p.n), m: int32(p.m), o: int32(p.o), k: int32(p.k)} //nolint:gosec // bounded MAYO dimensions
}

func (p Parameters) valid() bool { return validMAYOSpec(p.coreSpec()) }
func (p Parameters) String() string {
	if !p.valid() {
		return "mayo-invalid"
	}
	return p.name
}
func (p Parameters) v() int       { return p.n - p.o }
func (p Parameters) p3Elems() int { return mayoUpperCount(p.o) * p.m }

// PublicKeySize returns seedPK(16B) || packed(P3).
func (p Parameters) PublicKeySize() int {
	lay, ok := computeMAYOSizes(p.coreSpec())
	if !ok {
		return 0
	}
	return int(lay.pkSize)
}

// PrivateKeySize returns the 32-byte compact private seed length.
func (p Parameters) PrivateKeySize() int {
	lay, ok := computeMAYOSizes(p.coreSpec())
	if !ok {
		return 0
	}
	return int(lay.skSize)
}

// SignatureSize returns packed(k*n nibbles) || salt(24B).
func (p Parameters) SignatureSize() int {
	lay, ok := computeMAYOSizes(p.coreSpec())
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
	v := p.v()
	p1Len := (v * (v + 1) / 2) * p.m
	p2Len := v * p.o * p.m
	b1 := (p1Len + 1) / 2
	b2 := (p2Len + 1) / 2
	raw := make([]byte, b1+b2)
	xof := sha3.NewSHAKE256()
	_, _ = xof.Write([]byte(domExpandPK))
	_, _ = xof.Write([]byte{p.id})
	_, _ = xof.Write(seedPK)
	_, _ = xof.Read(raw)
	p1, ok1 := unpackNibbles(raw[:b1], p1Len)
	p2, ok2 := unpackNibbles(raw[b1:], p2Len)
	if !ok1 || !ok2 {
		return nil, nil, false
	}
	return p1, p2, true
}

func expandSecretParts(p Parameters, seedSK []byte) (seedPK, oil []byte, ok bool) {
	oLen := p.v() * p.o
	raw := make([]byte, seedPKSize+(oLen+1)/2)
	defer clearBytes(raw)
	xof := sha3.NewSHAKE256()
	defer xof.Reset()
	_, _ = xof.Write([]byte(domExpandSK))
	_, _ = xof.Write([]byte{p.id})
	_, _ = xof.Write(seedSK)
	_, _ = xof.Read(raw)
	seedPK = append([]byte(nil), raw[:seedPKSize]...)
	oil, ok = unpackNibbles(raw[seedPKSize:], oLen)
	if !ok {
		return nil, nil, false
	}
	return seedPK, oil, true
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

// PublicKey is an immutable compact MAYO verification key.
type PublicKey struct {
	params   Parameters
	raw      []byte
	pkDigest [32]byte
	p1       []byte
	p2       []byte
	p3       []byte
}

// ImportPublicKey parses a raw MAYO public key for p and copies its encoding.
func (p Parameters) ImportPublicKey(encoded []byte) (*PublicKey, error) {
	if !p.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	if len(encoded) != p.PublicKeySize() {
		return nil, pqc.ErrInvalidKey
	}
	cp := append([]byte(nil), encoded...)
	p1, p2, ok1 := expandPublicParts(p, cp[:seedPKSize])
	p3, ok3 := unpackNibbles(cp[seedPKSize:], p.p3Elems())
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

func (pk *PublicKey) hashTarget(ctxStr string, msg, salt []byte) ([]byte, bool) {
	p := pk.params
	raw := make([]byte, (p.m+1)/2)
	xof := sha3.NewSHAKE256()
	_, _ = xof.Write([]byte(domMsgHash))
	_, _ = xof.Write([]byte{p.id, byte(len(ctxStr))}) //nolint:gosec // context validated <= 255
	_, _ = xof.Write([]byte(ctxStr))
	_, _ = xof.Write(pk.pkDigest[:])
	_, _ = xof.Write(salt)
	_, _ = xof.Write(msg)
	_, _ = xof.Read(raw)
	return unpackNibbles(raw, p.m)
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

// PrivateKey is a MAYO signing key. Use AsSigner to borrow it as a standard signer.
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
	lMat []byte
}

// GenerateKey generates a MAYO keypair with crypto/rand.
func GenerateKey(p Parameters) (*PrivateKey, error) {
	return generateKey(p, nil)
}

// GenerateKeyWithRNG generates a MAYO keypair with the required provider.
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

// ImportSeed constructs a MAYO key from a seed for p.
func (p Parameters) ImportSeed(seed []byte) (*PrivateKey, error) {
	lay, ok := computeMAYOSizes(p.coreSpec())
	if !ok {
		return nil, pqc.ErrUnsupportedSuite
	}
	if len(seed) != int(lay.skSize) {
		return nil, pqc.ErrInvalidKey
	}
	var seedPK, oil, p1, p2, lMat, p3, pkRaw []byte
	var keyOK bool
	secretmem.Do(func() {
		var okS, okP, okL, okPack bool
		seedPK, oil, okS = expandSecretParts(p, seed)
		if !okS {
			return
		}
		p1, p2, okP = expandPublicParts(p, seedPK)
		if !okP {
			clearBytes(oil)
			return
		}
		lMat, p3, okL = computeLAndP3(p, p1, p2, oil)
		if !okL {
			clearBytes(oil)
			return
		}
		var packedP3 []byte
		packedP3, okPack = packNibbles(p3)
		if !okPack {
			clearBytes(oil)
			clearBytes(lMat)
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
	sk := &PrivateKey{params: p, pub: pub, oil: oil, lMat: lMat}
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

// ExportSeed returns a caller-owned copy of the MAYO seed.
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
	pqc.ClearBytes(sk.lMat)
	sk.oil = nil
	sk.lMat = nil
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

// AsSigner borrows sk as a crypto.MessageSigner. MAYO does not support prehashing.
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
	skey := mayoSignKey{
		params: sk.params,
		p1:     sk.pub.p1,
		seed:   sk.seed,
		oil:    sk.oil,
		lMat:   sk.lMat,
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
		_, _ = xof.Write([]byte{paramID, byte(len(ctxStr))}) //nolint:gosec // context validated <= 255
		_, _ = xof.Write([]byte(ctxStr))
		_, _ = xof.Write(seed[:])
		_, _ = xof.Write(msg)
		_, _ = xof.Read(salt[:])
	})
}

type mayoSignKey struct {
	params Parameters
	p1     []byte
	seed   [seedSKSize]byte
	oil    []byte
	lMat   []byte
}

func (sk *mayoSignKey) solveAndPack(target []byte, salt [saltSize]byte) ([]byte, error) {
	p := sk.params
	v, o, k := p.v(), p.o, p.k
	sampleLen := (k*v + k*o + 1) / 2
	sampleRaw := make([]byte, sampleLen)
	defer clearBytes(sampleRaw)

	for ctr := range uint32(maxSignTries) {
		var cBuf [4]byte
		binary.BigEndian.PutUint32(cBuf[:], ctr)
		xof := sha3.NewSHAKE256()
		_, _ = xof.Write([]byte(domVinegar))
		_, _ = xof.Write([]byte{p.id})
		_, _ = xof.Write(sk.seed[:])
		_, _ = xof.Write(target)
		_, _ = xof.Write(salt[:])
		_, _ = xof.Write(cBuf[:])
		_, _ = xof.Read(sampleRaw)
		xof.Reset()

		allNibbles, okU := unpackNibbles(sampleRaw, k*v+k*o)
		if !okU {
			return nil, pqc.ErrInvalidSignature
		}
		vVecs, freeVals := allNibbles[:k*v], allNibbles[k*v:]
		xSol, fullRank, okS := sk.trySolveWhipped(vVecs, target, freeVals)
		if !okS {
			clearBytes(allNibbles)
			return nil, pqc.ErrInvalidSignature
		}
		if !fullRank {
			clearBytes(allNibbles)
			continue
		}
		sigElems := sk.assembleSignature(vVecs, xSol)
		clearBytes(allNibbles)
		clearBytes(xSol)
		packed, okP := packNibbles(sigElems)
		clearBytes(sigElems)
		if !okP {
			return nil, pqc.ErrInvalidSignature
		}
		return append(packed, salt[:]...), nil
	}
	return nil, pqc.ErrInvalidSignature
}

func (sk *mayoSignKey) trySolveWhipped(vVecs, target, freeVals []byte) (sol []byte, fullRank, ok bool) {
	p := sk.params
	v, o, k, m := p.v(), p.o, p.k, p.m
	mBlocks := make([][]byte, k)
	for i := range k {
		mBlocks[i] = sk.computeViTimesL(vVecs[i*v : (i+1)*v])
	}
	defer func() {
		for i := range k {
			clearBytes(mBlocks[i])
		}
	}()
	rhs := append([]byte(nil), target...)
	cols := k * o
	aMat := make([]byte, m*cols)
	defer clearBytes(rhs)
	defer clearBytes(aMat)

	ct := colShiftTarget{p: p, aMat: aMat, totalCols: cols}
	ell := 0
	for i := range k {
		vi := vVecs[i*v : (i+1)*v]
		for j := i; j < k; j++ {
			vj := vVecs[j*v : (j+1)*v]
			term, okV := evalVinegarPair(p, sk.p1, vi, vj)
			if !okV {
				return nil, false, false
			}
			addShiftedModF(p, rhs, term, ell)
			clearBytes(term)
			ct.addBlock(j*o, mBlocks[i], ell)
			if i != j {
				ct.addBlock(i*o, mBlocks[j], ell)
			}
			ell++
		}
	}
	ls, okLS := newLinSys(m, cols, aMat, rhs)
	if !okLS {
		return nil, false, false
	}
	sol, fullRank = solveUnderdetermined(ls, freeVals)
	return sol, fullRank, true
}

func (sk *mayoSignKey) computeViTimesL(vi []byte) []byte {
	p := sk.params
	v, o, m := p.v(), p.o, p.m
	out := make([]byte, o*m)
	for row := range v {
		for col := range o {
			lBase := (row*o + col) * m
			mulAddGF16(out[col*m:(col+1)*m], sk.lMat[lBase:lBase+m], vi[row])
		}
	}
	return out
}

func (sk *mayoSignKey) assembleSignature(vVecs, xSol []byte) []byte {
	p := sk.params
	v, o, k := p.v(), p.o, p.k
	out := make([]byte, k*p.n)
	for i := range k {
		si := out[i*p.n : (i+1)*p.n]
		vi := vVecs[i*v : (i+1)*v]
		xi := xSol[i*o : (i+1)*o]
		copy(si[:v], vi)
		for row := range v {
			for col := range o {
				si[row] ^= gf16Mul(sk.oil[row*o+col], xi[col])
			}
		}
		copy(si[v:], xi)
	}
	return out
}

func (pk *PublicKey) verifySigBody(ctxStr string, msg, sig []byte, split int) error {
	sAll, okS := unpackNibbles(sig[:split], pk.params.k*pk.params.n)
	want, okW := pk.hashTarget(ctxStr, msg, sig[split:])
	if !okS || !okW {
		return pqc.ErrInvalidSignature
	}
	got, okG := pk.evalWhippedMap(sAll)
	if !okG || subtle.ConstantTimeCompare(got, want) != 1 {
		return pqc.ErrInvalidSignature
	}
	return nil
}

// Verify checks a MAYO signature against msg with an empty context.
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
	split, ok := mayoVerifyInputsValid(pk.params.coreSpec(), len(pk.raw), len(sig), len(ctxStr))
	if !ok {
		return pqc.ErrInvalidSignature
	}
	return pk.verifySigBody(ctxStr, msg, sig, split)
}

//go:noinline
func clearBytes(b []byte) {
	subtleext.ClearBytes(b)
}
