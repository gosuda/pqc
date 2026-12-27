// Package mayo implements an experimental clean-room v0 track of NIST Round 3
// MAYO whipped UOV multivariate signatures over GF(16).
//
// This package lives in the permanently v0 experimental module. It is NOT constant-time
// and sits outside L0-L3 formal verification and Binsec/Rel audits.
package mayo

import (
	"crypto"
	"crypto/rand"
	"crypto/sha3"
	"crypto/subtle"
	"encoding/binary"
	"io"
	"runtime"
	"sync"

	"gosuda.org/pqc"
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

func (p Parameters) valid() bool { return p.id >= 1 && p.id <= 4 }
func (p Parameters) String() string {
	if !p.valid() {
		return "mayo-invalid"
	}
	return p.name
}
func (p Parameters) v() int       { return p.n - p.o }
func (p Parameters) p3Elems() int { return (p.o * (p.o + 1) / 2) * p.m }

// PublicKeySize returns seedPK(16B) || packed(P3).
func (p Parameters) PublicKeySize() int {
	if !p.valid() {
		return 0
	}
	return seedPKSize + (p.p3Elems()+1)/2
}

// PrivateKeySize returns the 32-byte compact private seed length.
func (p Parameters) PrivateKeySize() int {
	if !p.valid() {
		return 0
	}
	return seedSKSize
}

// SignatureSize returns packed(k*n nibbles) || salt(24B).
func (p Parameters) SignatureSize() int {
	if !p.valid() {
		return 0
	}
	return (p.k*p.n+1)/2 + saltSize
}

func expandPublicParts(p Parameters, seedPK []byte) (p1, p2 []byte) {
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
	return unpackNibbles(raw[:b1], p1Len), unpackNibbles(raw[b1:], p2Len)
}

func expandSecretParts(p Parameters, seedSK []byte) (seedPK, oil []byte) {
	oLen := p.v() * p.o
	raw := make([]byte, seedPKSize+(oLen+1)/2)
	xof := sha3.NewSHAKE256()
	_, _ = xof.Write([]byte(domExpandSK))
	_, _ = xof.Write([]byte{p.id})
	_, _ = xof.Write(seedSK)
	_, _ = xof.Read(raw)
	seedPK = append([]byte(nil), raw[:seedPKSize]...)
	oil = unpackNibbles(raw[seedPKSize:], oLen)
	clearBytes(raw)
	return seedPK, oil
}

func resolveContext(opts crypto.SignerOpts) (string, error) {
	switch o := opts.(type) {
	case nil:
		return "", nil
	case *pqc.SignOptions:
		return resolveSignOptions(o)
	case crypto.Hash:
		if o != 0 {
			return "", pqc.ErrInvalidInput
		}
		return "", nil
	default:
		return "", pqc.ErrInvalidInput
	}
}

func resolveSignOptions(o *pqc.SignOptions) (string, error) {
	if o == nil {
		return "", nil
	}
	ph, err := o.Validate()
	if err != nil {
		return "", err
	}
	if o.ExternalMu || ph != pqc.PreHashNone || o.Hash != 0 {
		return "", pqc.ErrInvalidInput
	}
	return o.Context, nil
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

// NewPublicKey parses a compact MAYO public key.
func NewPublicKey(p Parameters, encoded []byte) (*PublicKey, error) {
	if !p.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	if len(encoded) != p.PublicKeySize() {
		return nil, pqc.ErrInvalidKey
	}
	cp := append([]byte(nil), encoded...)
	p1, p2 := expandPublicParts(p, cp[:seedPKSize])
	p3 := unpackNibbles(cp[seedPKSize:], p.p3Elems())
	return &PublicKey{
		params:   p,
		raw:      cp,
		pkDigest: sha3.Sum256(cp),
		p1:       p1,
		p2:       p2,
		p3:       p3,
	}, nil
}

func (pk *PublicKey) hashTarget(ctxStr string, msg, salt []byte) []byte {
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

func (pk *PublicKey) Parameters() Parameters {
	if pk == nil {
		return Parameters{}
	}
	return pk.params
}

func (pk *PublicKey) Bytes() []byte {
	if pk == nil || !pk.params.valid() || len(pk.raw) == 0 {
		return nil
	}
	return append([]byte(nil), pk.raw...)
}

func (pk *PublicKey) Equal(x crypto.PublicKey) bool {
	other, ok := x.(*PublicKey)
	if !ok || pk == nil || other == nil || !pk.params.valid() || pk.params != other.params || len(pk.raw) == 0 || len(other.raw) == 0 {
		return false
	}
	return subtle.ConstantTimeCompare(pk.raw, other.raw) == 1
}

// PrivateKey is a MAYO signing key implementing crypto.Signer and crypto.MessageSigner.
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

func GenerateKey(p Parameters) (*PrivateKey, error) {
	if !p.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	var seed [seedSKSize]byte
	if _, err := rand.Read(seed[:]); err != nil {
		return nil, err
	}
	defer clearBytes(seed[:])
	return NewPrivateKey(p, seed[:])
}

func NewPrivateKey(p Parameters, seed []byte) (*PrivateKey, error) {
	if !p.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	if len(seed) != seedSKSize {
		return nil, pqc.ErrInvalidKey
	}
	seedPK, oil := expandSecretParts(p, seed)
	p1, p2 := expandPublicParts(p, seedPK)
	lMat, p3 := computeLAndP3(p, p1, p2, oil)
	pkRaw := make([]byte, 0, p.PublicKeySize())
	pkRaw = append(pkRaw, seedPK...)
	pkRaw = append(pkRaw, packNibbles(p3)...)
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

func (sk *PrivateKey) Parameters() Parameters {
	if sk == nil {
		return Parameters{}
	}
	return sk.params
}

func (sk *PrivateKey) PublicKey() *PublicKey {
	if sk == nil {
		return nil
	}
	return sk.pub
}

func (sk *PrivateKey) Public() crypto.PublicKey {
	if sk == nil || sk.pub == nil {
		return nil
	}
	return sk.pub
}

// Seed returns a fresh copy of the 32-byte MAYO seed.
func (sk *PrivateKey) Seed() ([]byte, error) {
	out := make([]byte, seedSKSize)
	if err := sk.SeedTo(out); err != nil {
		return nil, err
	}
	return out, nil
}

// SeedTo writes the 32-byte MAYO seed into dst without allocating.
func (sk *PrivateKey) SeedTo(dst []byte) error {
	if sk == nil || !sk.params.valid() {
		return pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed {
		return pqc.ErrKeyDestroyed
	}
	if sk.pub == nil {
		return pqc.ErrInvalidKey
	}
	if len(dst) != seedSKSize {
		return pqc.ErrShortBuffer
	}
	copy(dst, sk.seed[:])
	return nil
}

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
	okA := sk.copySeed(&a)
	okB := other.copySeed(&b)
	eq := okA && okB && subtle.ConstantTimeCompare(a[:], b[:]) == 1
	clearBytes(a[:])
	clearBytes(b[:])
	return eq
}

func (sk *PrivateKey) copySeed(dst *[seedSKSize]byte) bool {
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed || sk.pub == nil {
		return false
	}
	*dst = sk.seed
	return true
}

func (sk *PrivateKey) Sign(r io.Reader, msg []byte, opts crypto.SignerOpts) ([]byte, error) {
	return sk.signCore(r, msg, opts, false)
}

func (sk *PrivateKey) SignMessage(r io.Reader, msg []byte, opts crypto.SignerOpts) ([]byte, error) {
	return sk.signCore(r, msg, opts, false)
}

func (sk *PrivateKey) SignDeterministic(msg []byte, opts crypto.SignerOpts) ([]byte, error) {
	return sk.signCore(nil, msg, opts, true)
}

func (sk *PrivateKey) signCore(r io.Reader, msg []byte, opts crypto.SignerOpts, deterministic bool) ([]byte, error) {
	if sk == nil || !sk.params.valid() {
		return nil, pqc.ErrInvalidKey
	}
	ctxStr, err := resolveContext(opts)
	if err != nil {
		return nil, err
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed {
		return nil, pqc.ErrKeyDestroyed
	}
	if sk.pub == nil {
		return nil, pqc.ErrInvalidKey
	}
	salt, err := sk.deriveSaltLocked(r, ctxStr, msg, deterministic)
	if err != nil {
		return nil, err
	}
	target := sk.pub.hashTarget(ctxStr, msg, salt[:])
	return sk.solveAndPackLocked(target, salt)
}

// +checklocksread:sk.mu
func (sk *PrivateKey) deriveSaltLocked(r io.Reader, ctxStr string, msg []byte, deterministic bool) ([saltSize]byte, error) {
	var salt [saltSize]byte
	if !deterministic {
		if r == nil {
			r = rand.Reader
		}
		if _, err := io.ReadFull(r, salt[:]); err != nil {
			return salt, err
		}
		return salt, nil
	}
	xof := sha3.NewSHAKE256()
	_, _ = xof.Write([]byte(domSalt))
	_, _ = xof.Write([]byte{sk.params.id, byte(len(ctxStr))}) //nolint:gosec // context validated <= 255
	_, _ = xof.Write([]byte(ctxStr))
	_, _ = xof.Write(sk.seed[:])
	_, _ = xof.Write(msg)
	_, _ = xof.Read(salt[:])
	return salt, nil
}

// +checklocksread:sk.mu
func (sk *PrivateKey) solveAndPackLocked(target []byte, salt [saltSize]byte) ([]byte, error) {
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

		allNibbles := unpackNibbles(sampleRaw, k*v+k*o)
		vVecs, freeVals := allNibbles[:k*v], allNibbles[k*v:]
		xSol, ok := sk.trySolveWhippedLocked(vVecs, target, freeVals)
		if !ok {
			clearBytes(allNibbles)
			continue
		}
		sigElems := sk.assembleSignatureLocked(vVecs, xSol)
		clearBytes(allNibbles)
		clearBytes(xSol)
		packed := packNibbles(sigElems)
		clearBytes(sigElems)
		return append(packed, salt[:]...), nil
	}
	return nil, pqc.ErrInvalidSignature
}

// +checklocksread:sk.mu
func (sk *PrivateKey) trySolveWhippedLocked(vVecs, target, freeVals []byte) ([]byte, bool) {
	p := sk.params
	v, o, k, m := p.v(), p.o, p.k, p.m
	mBlocks := make([][]byte, k)
	for i := range k {
		mBlocks[i] = sk.computeViTimesLLocked(vVecs[i*v : (i+1)*v])
	}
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
			term := evalVinegarPair(p, sk.pub.p1, vi, vj)
			addShiftedModF(p, rhs, term, ell)
			clearBytes(term)
			ct.addBlock(j*o, mBlocks[i], ell)
			if i != j {
				ct.addBlock(i*o, mBlocks[j], ell)
			}
			ell++
		}
	}
	for i := range k {
		clearBytes(mBlocks[i])
	}
	return solveUnderdetermined(newLinSys(m, cols, aMat, rhs), freeVals)
}

// +checklocksread:sk.mu
func (sk *PrivateKey) computeViTimesLLocked(vi []byte) []byte {
	p := sk.params
	v, o, m := p.v(), p.o, p.m
	out := make([]byte, o*m)
	for row := range v {
		if vi[row] == 0 {
			continue
		}
		for col := range o {
			lBase := (row*o + col) * m
			mulAddGF16(out[col*m:(col+1)*m], sk.lMat[lBase:lBase+m], vi[row])
		}
	}
	return out
}

// +checklocksread:sk.mu
func (sk *PrivateKey) assembleSignatureLocked(vVecs, xSol []byte) []byte {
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

// Verify checks a MAYO signature against pk, msg, and optional context.
func Verify(pk *PublicKey, msg, sig []byte, opts *pqc.SignOptions) error {
	if pk == nil || !pk.params.valid() || len(pk.raw) == 0 {
		return pqc.ErrInvalidKey
	}
	ctxStr, err := resolveContext(opts)
	if err != nil {
		return err
	}
	p := pk.params
	if len(sig) != p.SignatureSize() {
		return pqc.ErrInvalidSignature
	}
	split := (p.k*p.n + 1) / 2
	sAll := unpackNibbles(sig[:split], p.k*p.n)
	salt := sig[split:]
	want := pk.hashTarget(ctxStr, msg, salt)
	got := pk.evalWhippedMap(sAll)
	if subtle.ConstantTimeCompare(got, want) != 1 {
		return pqc.ErrInvalidSignature
	}
	return nil
}

//go:noinline
func clearBytes(b []byte) {
	clear(b)
	runtime.KeepAlive(b)
}
