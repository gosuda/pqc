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

// Constant-time GF(256) multiplication mod x^8 + x^4 + x^3 + x + 1 (0x11B).
func gf256Mul(a, b byte) byte {
	var res byte
	x, y := a, b
	for range 8 {
		mask := byte(0) - (y & 1)
		res ^= x & mask
		hi := byte(0) - (x >> 7)
		x = (x << 1) ^ (0x1B & hi)
		y >>= 1
	}
	return res
}

func gf256Inv(a byte) byte {
	// a^(254) = a^(2+4+8+16+32+64+128)
	res := byte(1)
	sq := a
	for range 7 {
		sq = gf256Mul(sq, sq)
		res = gf256Mul(res, sq)
	}
	return res
}

// Constant-time GF(16) multiplication mod x^4 + x + 1 (0x13).
func gf16Mul(a, b byte) byte {
	var res byte
	x, y := a&0x0F, b&0x0F
	for range 4 {
		mask := byte(0) - (y & 1)
		res ^= x & mask
		hi := byte(0) - ((x >> 3) & 1)
		x = ((x << 1) ^ (0x03 & hi)) & 0x0F
		y >>= 1
	}
	return res & 0x0F
}

func gf16Inv(a byte) byte {
	// a^(14) = a^(2+4+8)
	sq := gf16Mul(a, a)
	p4 := gf16Mul(sq, sq)
	p8 := gf16Mul(p4, p4)
	return gf16Mul(gf16Mul(sq, p4), p8)
}

func (p Parameters) mul(a, b byte) byte {
	if p.gf16 {
		return gf16Mul(a, b)
	}
	return gf256Mul(a, b)
}

func (p Parameters) inv(a byte) byte {
	if p.gf16 {
		return gf16Inv(a)
	}
	return gf256Inv(a)
}

func packFieldVec(gf16 bool, elems []byte) []byte {
	if !gf16 {
		return append([]byte(nil), elems...)
	}
	out := make([]byte, (len(elems)+1)/2)
	for i := range elems {
		if i%2 == 0 {
			out[i/2] |= elems[i] & 0x0F
		} else {
			out[i/2] |= (elems[i] & 0x0F) << 4
		}
	}
	return out
}

func unpackFieldVec(gf16 bool, raw []byte, n int) []byte {
	if !gf16 {
		out := make([]byte, n)
		copy(out, raw[:n])
		return out
	}
	out := make([]byte, n)
	for i := range n {
		if i%2 == 0 {
			out[i] = raw[i/2] & 0x0F
		} else {
			out[i] = (raw[i/2] >> 4) & 0x0F
		}
	}
	return out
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

// upperIdx returns the packed upper-triangular index for (i, j) with 0 <= i <= j < dim.
func upperIdx(dim, i, j int) int {
	return i*dim - i*(i-1)/2 + (j - i)
}

type f2Builder struct {
	p    Parameters
	p1   []byte
	oil  []byte
	temp []byte
	f2   []byte
}

func (b *f2Builder) accumPair(i, k int) {
	v, m := b.p.v, b.p.m
	p1Slice := b.p1[upperIdx(v, i, k)*m : (upperIdx(v, i, k)+1)*m]
	for j := range m {
		dstI := (i*m + j) * m
		okj := b.oil[k*m+j]
		mulAddSlice(b.p, b.temp[dstI:dstI+m], p1Slice, okj)
		if k > i {
			mulAddSlice(b.p, b.f2[dstI:dstI+m], p1Slice, okj)
			dstK := (k*m + j) * m
			mulAddSlice(b.p, b.f2[dstK:dstK+m], p1Slice, b.oil[i*m+j])
		}
	}
}

type p3EntryArgs struct {
	oil []byte
	a   int
	b   int
}

func accumP3Entry(p Parameters, dst, temp []byte, args p3EntryArgs) {
	v, m := p.v, p.m
	for i := range v {
		tB := (i*m + args.b) * m
		mulAddSlice(p, dst, temp[tB:tB+m], args.oil[i*m+args.a])
		if args.b > args.a {
			tA := (i*m + args.a) * m
			mulAddSlice(p, dst, temp[tA:tA+m], args.oil[i*m+args.b])
		}
	}
}

// computeF2AndP3 derives F2 = (P1 + P1^T)*O + P2 (v*m*m) and P3 = Upper(O^T*(P1*O + P2)).
func computeF2AndP3(p Parameters, p1, p2, oil []byte) (f2, p3 []byte) {
	v, m := p.v, p.m
	temp := make([]byte, v*m*m)
	f2 = make([]byte, v*m*m)
	copy(temp, p2)
	copy(f2, p2)

	b := f2Builder{p: p, p1: p1, oil: oil, temp: temp, f2: f2}
	for i := range v {
		for k := i; k < v; k++ {
			b.accumPair(i, k)
		}
	}

	p3 = make([]byte, p.p3Elems())
	for a := range m {
		for col := a; col < m; col++ {
			p3Slice := p3[upperIdx(m, a, col)*m : (upperIdx(m, a, col)+1)*m]
			accumP3Entry(p, p3Slice, temp, p3EntryArgs{oil: oil, a: a, b: col})
		}
	}
	clearBytes(temp)
	return f2, p3
}

func mulAddSlice(p Parameters, dst, src []byte, scalar byte) {
	if scalar == 0 {
		return
	}
	for eq := range dst {
		dst[eq] ^= p.mul(src[eq], scalar)
	}
}

func evalUpperQuad(p Parameters, dim int, mat, vec []byte) []byte {
	m := p.m
	out := make([]byte, m)
	for i := range dim {
		if vec[i] == 0 {
			continue
		}
		for j := i; j < dim; j++ {
			base := upperIdx(dim, i, j) * m
			mulAddSlice(p, out, mat[base:base+m], p.mul(vec[i], vec[j]))
		}
	}
	return out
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

func evalP1Only(p Parameters, p1, vVec []byte) []byte {
	return evalUpperQuad(p, p.v, p1, vVec)
}

// solveLinearSystem solves mat * y = rhs (m x m) over GF(q) via Gaussian elimination.
func solveLinearSystem(p Parameters, mat []byte, rhs []byte) ([]byte, bool) {
	m := p.m
	aug := make([]byte, m*(m+1))
	for r := range m {
		copy(aug[r*(m+1):r*(m+1)+m], mat[r*m:(r+1)*m])
		aug[r*(m+1)+m] = rhs[r]
	}
	defer clearBytes(aug)

	for col := range m {
		if !pivotRow(p, aug, m, col) {
			return nil, false
		}
		eliminateCol(p, aug, m, col)
	}
	y := make([]byte, m)
	for r := range m {
		y[r] = aug[r*(m+1)+m]
	}
	return y, true
}

func pivotRow(p Parameters, aug []byte, m, col int) bool {
	stride := m + 1
	for r := col + 1; r < m; r++ {
		if aug[col*stride+col] == 0 && aug[r*stride+col] != 0 {
			for c := col; c < stride; c++ {
				aug[col*stride+c] ^= aug[r*stride+c]
			}
		}
	}
	piv := aug[col*stride+col]
	if piv == 0 {
		return false
	}
	invPiv := p.inv(piv)
	for c := col; c < stride; c++ {
		aug[col*stride+c] = p.mul(aug[col*stride+c], invPiv)
	}
	return true
}

func eliminateCol(p Parameters, aug []byte, m, col int) {
	stride := m + 1
	pivRow := aug[col*stride : (col+1)*stride]
	for r := range m {
		if r == col {
			continue
		}
		f := aug[r*stride+col]
		if f == 0 {
			continue
		}
		row := aug[r*stride : (r+1)*stride]
		for c := col; c < stride; c++ {
			row[c] ^= p.mul(f, pivRow[c])
		}
	}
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
	case crypto.Hash:
		if o != 0 {
			return "", pqc.ErrInvalidInput
		}
		return "", nil
	default:
		return "", pqc.ErrInvalidInput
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
	pub       *PublicKey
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
	clearBytes(sk.seed[:])
	clearBytes(sk.oil)
	clearBytes(sk.f2)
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
