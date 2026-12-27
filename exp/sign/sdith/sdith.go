// Package sdith implements an experimental clean-room v0 track of NIST Round 3
// Syndrome-Decoding-in-the-Head (SDitH) signatures over GF(256) using
// VOLE-in-the-Head QuickSilver polynomial checks.
//
// This package lives in the permanently v0 experimental module. It is NOT constant-time
// and sits outside L0-L3 formal verification and Binsec/Rel audits.
package sdith

import (
	"crypto"
	"crypto/rand"
	"crypto/sha3"
	"crypto/subtle"
	"io"
	"runtime"
	"sync"

	"gosuda.org/pqc"
	"gosuda.org/pqc/exp/internal/voleith"
)

const (
	seedHSize  = 16
	seedSKSize = 32

	domExpandSK = "gosuda.pqc.exp.sdith.v1.expand.sk"
	domExpandH  = "gosuda.pqc.exp.sdith.v1.expand.h"
	domMu       = "gosuda.pqc.exp.sdith.v1.mu"
	domRho      = "gosuda.pqc.exp.sdith.v1.rho"
)

// Parameters identifies an SDitH-GF(256) parameter set.
type Parameters struct {
	id     uint8
	name   string
	n      int // total code length (split into blocks equal chunks of size n/blocks <= 255)
	k      int // code dimension (m = n - k parity-check rows)
	blocks int // number of regular-weight blocks
	t      int // exact Hamming weight per block (total weight w = blocks * t)
}

func SDitHL1GF256() Parameters {
	return Parameters{id: 1, name: "SDitH-L1-GF256", n: 230, k: 126, blocks: 2, t: 40}
}

func SDitHL3GF256() Parameters {
	return Parameters{id: 2, name: "SDitH-L3-GF256", n: 352, k: 192, blocks: 2, t: 60}
}

func SDitHL5GF256() Parameters {
	return Parameters{id: 3, name: "SDitH-L5-GF256", n: 480, k: 256, blocks: 2, t: 80}
}

func (p Parameters) voleCfg() voleith.Config {
	switch p.id {
	case 1:
		return voleith.Config{
			Field:       voleith.Field128(),
			Depths:      []uint8{8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8},
			WitnessBits: uint32((p.n + p.blocks*p.t) * 8), //nolint:gosec // bounded parameter dimensions
		}
	case 2:
		return voleith.Config{
			Field:       voleith.Field192(),
			Depths:      []uint8{8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8},
			WitnessBits: uint32((p.n + p.blocks*p.t) * 8), //nolint:gosec // bounded parameter dimensions
		}
	case 3:
		return voleith.Config{
			Field:       voleith.Field256(),
			Depths:      []uint8{8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8},
			WitnessBits: uint32((p.n + p.blocks*p.t) * 8), //nolint:gosec // bounded parameter dimensions
		}
	default:
		return voleith.Config{}
	}
}

func (p Parameters) valid() bool { return p.id >= 1 && p.id <= 3 }
func (p Parameters) String() string {
	if !p.valid() {
		return "sdith-invalid"
	}
	return p.name
}
func (p Parameters) m() int        { return p.n - p.k }
func (p Parameters) blockLen() int { return p.n / p.blocks }

// PublicKeySize returns seedH(16B) || syndrome(m bytes).
func (p Parameters) PublicKeySize() int {
	if !p.valid() {
		return 0
	}
	return seedHSize + p.m()
}

// PrivateKeySize returns the 32-byte compact private seed length.
func (p Parameters) PrivateKeySize() int {
	if !p.valid() {
		return 0
	}
	return seedSKSize
}

// SignatureSize returns the VOLEitH QuickSilver proof byte length.
func (p Parameters) SignatureSize() int {
	if !p.valid() {
		return 0
	}
	return p.voleCfg().ProofSize()
}

// expandParityMatrix expands the non-systematic right block H' (m x k) over GF(256).
// Full systematic parity check matrix is H = [I_m | H'].
func expandParityMatrix(p Parameters, seedH []byte) []byte {
	hMat := make([]byte, p.m()*p.k)
	xof := sha3.NewSHAKE256()
	_, _ = xof.Write([]byte(domExpandH))
	_, _ = xof.Write([]byte{p.id})
	_, _ = xof.Write(seedH)
	_, _ = xof.Read(hMat)
	return hMat
}

// sampleSecretVector derives seedH and a weight-(blocks*t) vector x in GF(256)^n
// with exact Hamming weight t in each block of size n/blocks, plus monic locator polynomials S_b(X).
func sampleSecretVector(p Parameters, seedSK []byte) (seedH, xVec, locCoeffs []byte) {
	xof := sha3.NewSHAKE256()
	_, _ = xof.Write([]byte(domExpandSK))
	_, _ = xof.Write([]byte{p.id})
	_, _ = xof.Write(seedSK)

	seedH = make([]byte, seedHSize)
	_, _ = xof.Read(seedH)

	bLen := p.blockLen()
	xVec = make([]byte, p.n)
	locCoeffs = make([]byte, p.blocks*p.t)
	randBuf := make([]byte, 4)
	defer clearBytes(randBuf)

	for blk := range p.blocks {
		perm := make([]int32, bLen)
		for i := range bLen {
			perm[i] = int32(i)
		}
		// Fisher-Yates shuffle to select t distinct positions in block.
		for i := range p.t {
			_, _ = xof.Read(randBuf[:2])
			j := i + int(uint16(randBuf[0])|uint16(randBuf[1])<<8)%(bLen-i)
			perm[i], perm[j] = perm[j], perm[i]
		}
		roots := make([]byte, p.t)
		for i := range p.t {
			pos := int(perm[i])
			// Sample non-zero GF(256) value in 1..255.
			var val byte
			for val == 0 {
				_, _ = xof.Read(randBuf[:1])
				val = randBuf[0]
			}
			xVec[blk*bLen+pos] = val
			roots[i] = byte((pos + 1) & 0xFF) // distinct evaluation points alpha_j = j+1 in 1..bLen
		}
		// Build monic locator polynomial S(X) = prod_{r in roots} (X ^ r) of degree t.
		poly := buildMonicLocator(roots)
		copy(locCoeffs[blk*p.t:(blk+1)*p.t], poly[:p.t])
		clearBytes(poly)
		clearBytes(roots)
		clearInts(perm)
	}
	return seedH, xVec, locCoeffs
}

// buildMonicLocator returns coefficients [c_0, ..., c_{t-1}, 1] of prod_{r in roots} (X + r).
func buildMonicLocator(roots []byte) []byte {
	t := len(roots)
	poly := make([]byte, t+1)
	poly[0] = 1
	for i, r := range roots {
		// Multiply poly by (X + r) in GF(256)[X].
		for d := i + 1; d >= 1; d-- {
			poly[d] = poly[d-1] ^ voleith.GF256Mul(poly[d], r)
		}
		poly[0] = voleith.GF256Mul(poly[0], r)
	}
	return poly
}

func computeSyndrome(p Parameters, hMat, xVec []byte) []byte {
	m, k := p.m(), p.k
	y := make([]byte, m)
	for r := range m {
		acc := xVec[r]
		row := hMat[r*k : (r+1)*k]
		for c := range k {
			acc ^= voleith.GF256Mul(row[c], xVec[m+c])
		}
		y[r] = acc
	}
	return y
}

// evalSDitHProver checks H*x == y (linear) and x_j * S_b(alpha_j) == 0 (degree-2) on prover.
func evalSDitHProver(p Parameters, hMat, y []byte, ps *voleith.ProverState) {
	f := ps.Field
	m, k := p.m(), p.k
	xAuth := make([]voleith.ValTag, p.n)
	for i := range p.n {
		xAuth[i] = ps.WitnessByte(i)
	}
	// 1. Linear syndrome check: (H * x)[r] + y[r] == 0.
	for r := range m {
		acc := xAuth[r]
		row := hMat[r*k : (r+1)*k]
		for c := range k {
			coeff := f.EmbedByte(row[c])
			acc.Val = f.Add(acc.Val, f.Mul(coeff, xAuth[m+c].Val))
			acc.Tag = f.Add(acc.Tag, f.Mul(coeff, xAuth[m+c].Tag))
		}
		acc.Val = f.Add(acc.Val, f.EmbedByte(y[r]))
		ps.AddLinear(acc)
	}
	// 2. Degree-2 weight check: x_j * S_b(alpha_j) == 0 for every j in every block b.
	bLen := p.blockLen()
	for blk := range p.blocks {
		coeffs := make([]voleith.ValTag, p.t)
		for d := range p.t {
			coeffs[d] = ps.WitnessByte(p.n + blk*p.t + d)
		}
		for pos := range bLen {
			alpha := byte(pos + 1)
			sVal := evalLocatorProver(f, coeffs, alpha)
			ps.AddQuad(xAuth[blk*bLen+pos], sVal, voleith.ValTag{})
		}
	}
}

func evalLocatorProver(f voleith.Field, coeffs []voleith.ValTag, alpha byte) voleith.ValTag {
	var acc voleith.ValTag
	pow := byte(1)
	for _, c := range coeffs {
		pEmb := f.EmbedByte(pow)
		acc.Val = f.Add(acc.Val, f.Mul(pEmb, c.Val))
		acc.Tag = f.Add(acc.Tag, f.Mul(pEmb, c.Tag))
		pow = voleith.GF256Mul(pow, alpha)
	}
	// Monic leading term 1 * alpha^t.
	acc.Val = f.Add(acc.Val, f.EmbedByte(pow))
	return acc
}

// evalSDitHVerifier runs the matching QuickSilver syndrome + locator checks on verifier.
func evalSDitHVerifier(p Parameters, hMat, y []byte, vs *voleith.VerifierState) {
	f := vs.Field
	m, k := p.m(), p.k
	xQ := make([]voleith.Elem, p.n)
	for i := range p.n {
		xQ[i] = vs.WitnessByte(i)
	}
	for r := range m {
		acc := xQ[r]
		row := hMat[r*k : (r+1)*k]
		for c := range k {
			acc = f.Add(acc, f.Mul(f.EmbedByte(row[c]), xQ[m+c]))
		}
		acc = f.Add(acc, f.Mul(f.EmbedByte(y[r]), vs.Delta))
		vs.AddLinear(acc)
	}
	bLen := p.blockLen()
	for blk := range p.blocks {
		coeffsQ := make([]voleith.Elem, p.t)
		for d := range p.t {
			coeffsQ[d] = vs.WitnessByte(p.n + blk*p.t + d)
		}
		for pos := range bLen {
			alpha := byte(pos + 1)
			sQ := evalLocatorVerifier(f, coeffsQ, alpha, vs.Delta)
			vs.AddQuad(xQ[blk*bLen+pos], sQ, voleith.Elem{})
		}
	}
}

func evalLocatorVerifier(f voleith.Field, coeffsQ []voleith.Elem, alpha byte, delta voleith.Elem) voleith.Elem {
	var acc voleith.Elem
	pow := byte(1)
	for _, c := range coeffsQ {
		acc = f.Add(acc, f.Mul(f.EmbedByte(pow), c))
		pow = voleith.GF256Mul(pow, alpha)
	}
	return f.Add(acc, f.Mul(f.EmbedByte(pow), delta))
}

func hashMu(p Parameters, pkRaw []byte, ctxStr string, msg []byte) []byte {
	out := make([]byte, 2*p.voleCfg().Field.BytesLen())
	xof := sha3.NewSHAKE256()
	_, _ = xof.Write([]byte(domMu))
	_, _ = xof.Write([]byte{p.id, byte(len(ctxStr))}) //nolint:gosec // context validated <= 255
	_, _ = xof.Write([]byte(ctxStr))
	_, _ = xof.Write(pkRaw)
	_, _ = xof.Write(msg)
	_, _ = xof.Read(out)
	return out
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

// PublicKey is an immutable SDitH-GF(256) public key (seedH || syndrome y).
type PublicKey struct {
	params Parameters
	raw    []byte
	hMat   []byte
}

func NewPublicKey(p Parameters, encoded []byte) (*PublicKey, error) {
	if !p.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	if len(encoded) != p.PublicKeySize() {
		return nil, pqc.ErrInvalidKey
	}
	cp := append([]byte(nil), encoded...)
	return &PublicKey{
		params: p,
		raw:    cp,
		hMat:   expandParityMatrix(p, cp[:seedHSize]),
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

// PrivateKey is an SDitH signing key implementing crypto.Signer and crypto.MessageSigner.
type PrivateKey struct {
	mu sync.RWMutex
	// +checklocks:mu
	destroyed bool
	params    Parameters
	pub       *PublicKey // zeroize:public
	// +checklocks:mu
	seed [seedSKSize]byte
	// +checklocks:mu
	witness []byte // x (n bytes) || locCoeffs (blocks*t bytes)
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
	seedH, xVec, locCoeffs := sampleSecretVector(p, seed)
	hMat := expandParityMatrix(p, seedH)
	y := computeSyndrome(p, hMat, xVec)
	pkRaw := make([]byte, 0, p.PublicKeySize())
	pkRaw = append(pkRaw, seedH...)
	pkRaw = append(pkRaw, y...)
	witness := make([]byte, 0, len(xVec)+len(locCoeffs))
	witness = append(witness, xVec...)
	witness = append(witness, locCoeffs...)
	clearBytes(xVec)
	clearBytes(locCoeffs)

	sk := &PrivateKey{
		params:  p,
		pub:     &PublicKey{params: p, raw: pkRaw, hMat: hMat},
		witness: witness,
	}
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

// Seed returns a fresh copy of the 32-byte SDitH seed.
func (sk *PrivateKey) Seed() ([]byte, error) {
	out := make([]byte, seedSKSize)
	if err := sk.SeedTo(out); err != nil {
		return nil, err
	}
	return out, nil
}

// SeedTo writes the 32-byte SDitH seed into dst without allocating.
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
	pqc.ClearBytes(sk.witness)
	sk.witness = nil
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
	mu := hashMu(sk.params, sk.pub.raw, ctxStr, msg)
	rho, err := sk.deriveRhoLocked(r, mu, deterministic)
	if err != nil {
		return nil, err
	}
	defer clearBytes(rho)

	y := sk.pub.raw[seedHSize:]
	in := voleith.ProveInput{Mu: mu, Rho: rho, Witness: sk.witness}
	proof := voleith.Prove(sk.params.voleCfg(), in, func(ps *voleith.ProverState) {
		evalSDitHProver(sk.params, sk.pub.hMat, y, ps)
	})
	return proof, nil
}

// +checklocksread:sk.mu
func (sk *PrivateKey) deriveRhoLocked(r io.Reader, mu []byte, deterministic bool) ([]byte, error) {
	var extra [32]byte
	if !deterministic {
		if r == nil {
			r = rand.Reader
		}
		if _, err := io.ReadFull(r, extra[:]); err != nil {
			return nil, err
		}
	}
	rho := make([]byte, 32)
	xof := sha3.NewSHAKE256()
	_, _ = xof.Write([]byte(domRho))
	_, _ = xof.Write([]byte{sk.params.id})
	_, _ = xof.Write(sk.seed[:])
	_, _ = xof.Write(mu)
	_, _ = xof.Write(extra[:])
	_, _ = xof.Read(rho)
	clearBytes(extra[:])
	return rho, nil
}

// Verify checks an SDitH VOLEitH signature against pk, msg, and optional context.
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
	mu := hashMu(p, pk.raw, ctxStr, msg)
	y := pk.raw[seedHSize:]
	ok := voleith.Verify(p.voleCfg(), mu, sig, func(vs *voleith.VerifierState) {
		evalSDitHVerifier(p, pk.hMat, y, vs)
	})
	if !ok {
		return pqc.ErrInvalidSignature
	}
	return nil
}

//go:noinline
func clearBytes(b []byte) {
	clear(b)
	runtime.KeepAlive(b)
}

//go:noinline
func clearInts(s []int32) {
	clear(s)
	runtime.KeepAlive(s)
}
