// Package uov implements an experimental clean-room v0 track of NIST Round 3
// Unbalanced Oil and Vinegar (UOV) compact pkc+skc multivariate signatures over GF(256) and GF(16).
//
// This package lives in the permanently v0 experimental module. It is NOT constant-time
// and sits outside L0-L3 formal verification and Binsec/Rel audits.
package uov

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

func (p Parameters) valid() bool { return p.id >= 1 && p.id <= 4 }
func (p Parameters) String() string {
	if !p.valid() {
		return "uov-invalid"
	}
	return p.name
}

func (p Parameters) packBytes(elems int) int {
	if p.gf16 {
		return (elems + 1) / 2
	}
	return elems
}

func (p Parameters) p3Elems() int { return (p.m * (p.m + 1) / 2) * p.m }

// PublicKeySize returns the compact pkc public key size: seedPK(16B) || packed(P3).
func (p Parameters) PublicKeySize() int {
	if !p.valid() {
		return 0
	}
	return seedPKSize + p.packBytes(p.p3Elems())
}

// PrivateKeySize returns the compact skc 32-byte private seed length.
func (p Parameters) PrivateKeySize() int {
	if !p.valid() {
		return 0
	}
	return seedSKSize
}

// SignatureSize returns the signature length: packed(s) || salt(16B).
func (p Parameters) SignatureSize() int {
	if !p.valid() {
		return 0
	}
	return p.packBytes(p.n) + saltSize
}

func expandPublicParts(p Parameters, seedPK []byte) (p1, p2 []byte) {
	p1Len := (p.v * (p.v + 1) / 2) * p.m
	p2Len := p.v * p.m * p.m
	raw := make([]byte, p.packBytes(p1Len)+p.packBytes(p2Len))
	xof := sha3.NewSHAKE256()
	_, _ = xof.Write([]byte(domExpandPK))
	_, _ = xof.Write([]byte{p.id})
	_, _ = xof.Write(seedPK)
	_, _ = xof.Read(raw)
	split := p.packBytes(p1Len)
	return unpackFieldVec(p.gf16, raw[:split], p1Len), unpackFieldVec(p.gf16, raw[split:], p2Len)
}

func expandSecretParts(p Parameters, seedSK []byte) (seedPK, oilMat []byte) {
	oLen := p.v * p.m
	raw := make([]byte, seedPKSize+p.packBytes(oLen))
	xof := sha3.NewSHAKE256()
	_, _ = xof.Write([]byte(domExpandSK))
	_, _ = xof.Write([]byte{p.id})
	_, _ = xof.Write(seedSK)
	_, _ = xof.Read(raw)
	seedPK = append([]byte(nil), raw[:seedPKSize]...)
	oilMat = unpackFieldVec(p.gf16, raw[seedPKSize:], oLen)
	clearBytes(raw)
	return seedPK, oilMat
}

// evalPublicMap evaluates P(x, y) = x^T P1 x + x^T P2 y + y^T P3 y in GF(q)^m.
func (pk *PublicKey) evalPublicMap(s []byte) []byte {
	p := pk.params
	v, m := p.v, p.m
	x, y := s[:v], s[v:]
	out := evalUpperQuad(p, v, pk.p1, x)
	for i := range v {
		if x[i] == 0 {
			continue
		}
		for j := range m {
			base := (i*m + j) * m
			mulAddSlice(p, out, pk.p2[base:base+m], p.mul(x[i], y[j]))
		}
	}
	p3Part := evalUpperQuad(p, m, pk.p3, y)
	for eq := range m {
		out[eq] ^= p3Part[eq]
	}
	return out
}

func (pk *PublicKey) hashTarget(ctxStr string, msg, salt []byte) []byte {
	p := pk.params
	raw := make([]byte, p.packBytes(p.m))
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

// PublicKey is an immutable compact UOV verification key.
type PublicKey struct {
	params   Parameters
	raw      []byte
	pkDigest [32]byte
	p1       []byte
	p2       []byte
	p3       []byte
}

// NewPublicKey parses a compact pkc UOV public key.
func NewPublicKey(p Parameters, encoded []byte) (*PublicKey, error) {
	if !p.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	if len(encoded) != p.PublicKeySize() {
		return nil, pqc.ErrInvalidKey
	}
	cp := append([]byte(nil), encoded...)
	p1, p2 := expandPublicParts(p, cp[:seedPKSize])
	p3 := unpackFieldVec(p.gf16, cp[seedPKSize:], p.p3Elems())
	return &PublicKey{
		params:   p,
		raw:      cp,
		pkDigest: sha3.Sum256(cp),
		p1:       p1,
		p2:       p2,
		p3:       p3,
	}, nil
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

// PrivateKey is a UOV signing key implementing crypto.Signer and crypto.MessageSigner.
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

// GenerateKey generates a fresh UOV keypair for p.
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

// NewPrivateKey expands a 32-byte UOV compact seed into a full signing keypair.
func NewPrivateKey(p Parameters, seed []byte) (*PrivateKey, error) {
	if !p.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	if len(seed) != seedSKSize {
		return nil, pqc.ErrInvalidKey
	}
	seedPK, oil := expandSecretParts(p, seed)
	p1, p2 := expandPublicParts(p, seedPK)
	f2, p3 := computeF2AndP3(p, p1, p2, oil)
	pkRaw := make([]byte, 0, p.PublicKeySize())
	pkRaw = append(pkRaw, seedPK...)
	pkRaw = append(pkRaw, packFieldVec(p.gf16, p3)...)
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

// Seed returns a fresh copy of the 32-byte UOV seed.
func (sk *PrivateKey) Seed() ([]byte, error) {
	out := make([]byte, seedSKSize)
	if err := sk.SeedTo(out); err != nil {
		return nil, err
	}
	return out, nil
}

// SeedTo writes the 32-byte UOV seed into dst without allocating.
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
	pqc.ClearBytes(sk.f2)
	sk.oil = nil
	sk.f2 = nil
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
	_, _ = xof.Write([]byte{sk.params.id, byte(len(ctxStr))}) //nolint:gosec // context length validated <= 255
	_, _ = xof.Write([]byte(ctxStr))
	_, _ = xof.Write(sk.seed[:])
	_, _ = xof.Write(msg)
	_, _ = xof.Read(salt[:])
	return salt, nil
}

// +checklocksread:sk.mu
func (sk *PrivateKey) solveAndPackLocked(target []byte, salt [saltSize]byte) ([]byte, error) {
	p := sk.params
	v, m := p.v, p.m
	vBuf := make([]byte, p.packBytes(v))
	defer clearBytes(vBuf)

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
		_, _ = xof.Read(vBuf)

		vVec := unpackFieldVec(p.gf16, vBuf, v)
		y, ok := sk.trySolveVinegarLocked(vVec, target)
		if !ok {
			clearBytes(vVec)
			continue
		}
		s := make([]byte, p.n)
		copy(s[:v], vVec)
		for i := range v {
			for j := range m {
				s[i] ^= p.mul(sk.oil[i*m+j], y[j])
			}
		}
		copy(s[v:], y)
		clearBytes(vVec)
		clearBytes(y)
		packed := packFieldVec(p.gf16, s)
		clearBytes(s)
		return append(packed, salt[:]...), nil
	}
	return nil, pqc.ErrInvalidSignature
}

// +checklocksread:sk.mu
func (sk *PrivateKey) trySolveVinegarLocked(vVec, target []byte) ([]byte, bool) {
	p := sk.params
	v, m := p.v, p.m
	rhs := evalP1Only(p, sk.pub.p1, vVec)
	for eq := range m {
		rhs[eq] ^= target[eq]
	}
	lin := make([]byte, m*m)
	for i := range v {
		vi := vVec[i]
		if vi == 0 {
			continue
		}
		for j := range m {
			fBase := (i*m + j) * m
			for eq := range m {
				lin[eq*m+j] ^= p.mul(vi, sk.f2[fBase+eq])
			}
		}
	}
	defer clearBytes(lin)
	defer clearBytes(rhs)
	return solveLinearSystem(p, lin, rhs)
}

// Verify checks a UOV signature against pk, msg, and optional context.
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
	split := p.packBytes(p.n)
	sVec := unpackFieldVec(p.gf16, sig[:split], p.n)
	salt := sig[split:]
	want := pk.hashTarget(ctxStr, msg, salt)
	got := pk.evalPublicMap(sVec)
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
