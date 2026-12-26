// Package faest implements an experimental clean-room v0 track of NIST Round 3
// FAEST v2 signatures based on the AES one-way function and VOLE-in-the-Head
// QuickSilver ZK proofs.
//
// This package lives in the permanently v0 experimental module. It is NOT constant-time
// and sits outside L0-L3 formal verification and Binsec/Rel audits.
package faest

import (
	"crypto"
	"crypto/aes"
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
	domMu  = "gosuda.pqc.exp.faest.v1.mu"
	domRho = "gosuda.pqc.exp.faest.v1.rho"
)

// Parameters identifies a FAEST parameter set (AES-128/192/256 OWF + VOLEitH).
type Parameters struct {
	id       uint8
	name     string
	keyBytes int
	blocks   int // 1 block for AES-128, 2 blocks for AES-192/256
	rounds   int
	ksSBoxes int
}

func FAEST128f() Parameters {
	return Parameters{id: 1, name: "FAEST-128f", keyBytes: 16, blocks: 1, rounds: 10, ksSBoxes: 40}
}

func FAEST128s() Parameters {
	return Parameters{id: 2, name: "FAEST-128s", keyBytes: 16, blocks: 1, rounds: 10, ksSBoxes: 40}
}

func FAEST192f() Parameters {
	return Parameters{id: 3, name: "FAEST-192f", keyBytes: 24, blocks: 2, rounds: 12, ksSBoxes: 32}
}

func FAEST256f() Parameters {
	return Parameters{id: 4, name: "FAEST-256f", keyBytes: 32, blocks: 2, rounds: 14, ksSBoxes: 52}
}

func (p Parameters) voleCfg() voleith.Config {
	switch p.id {
	case 1:
		return voleith.Config{
			Field:       voleith.Field128(),
			Depths:      []int{8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8},
			WitnessBits: (16 + 40 + 160) * 8,
		}
	case 2:
		return voleith.Config{
			Field:       voleith.Field128(),
			Depths:      []int{12, 12, 12, 12, 12, 12, 12, 11, 11, 11, 11},
			WitnessBits: (16 + 40 + 160) * 8,
		}
	case 3:
		return voleith.Config{
			Field:       voleith.Field192(),
			Depths:      []int{8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8},
			WitnessBits: (24 + 32 + 2*12*16) * 8,
		}
	case 4:
		return voleith.Config{
			Field:       voleith.Field256(),
			Depths:      []int{8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8},
			WitnessBits: (32 + 52 + 2*14*16) * 8,
		}
	default:
		return voleith.Config{}
	}
}

func (p Parameters) valid() bool { return p.id >= 1 && p.id <= 4 }
func (p Parameters) String() string {
	if !p.valid() {
		return "faest-invalid"
	}
	return p.name
}

// PublicKeySize returns len(x) + len(y) = 2 * blocks * 16 bytes.
func (p Parameters) PublicKeySize() int {
	if !p.valid() {
		return 0
	}
	return 2 * p.blocks * 16
}

// PrivateKeySize returns len(k) + len(x) bytes.
func (p Parameters) PrivateKeySize() int {
	if !p.valid() {
		return 0
	}
	return p.keyBytes + p.blocks*16
}

// SignatureSize returns the VOLEitH QuickSilver proof byte length.
func (p Parameters) SignatureSize() int {
	if !p.valid() {
		return 0
	}
	return p.voleCfg().ProofSize()
}

var aesRcon = [11]byte{0x00, 0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80, 0x1B, 0x36}

// aesAffineBit computes bit i of AES affine transform A*b ^ 0x63 from 8 input bits.
func aesAffineBits(in [8]voleith.Elem, delta voleith.Elem, addConst bool) [8]voleith.Elem {
	var out [8]voleith.Elem
	const c = byte(0x63)
	for i := range 8 {
		v := in[i]
		v = xorElem(v, in[(i+4)&7])
		v = xorElem(v, in[(i+5)&7])
		v = xorElem(v, in[(i+6)&7])
		v = xorElem(v, in[(i+7)&7])
		if addConst && (c>>i)&1 == 1 {
			v = xorElem(v, delta)
		}
		out[i] = v
	}
	return out
}

func aesAffineByte(b byte) byte {
	var out byte
	for i := range 8 {
		bit := ((b >> i) ^ (b >> ((i + 4) & 7)) ^ (b >> ((i + 5) & 7)) ^ (b >> ((i + 6) & 7)) ^ (b >> ((i + 7) & 7)) ^ (0x63 >> i)) & 1
		out |= bit << i
	}
	return out
}

// gf256SqBits computes the GF(2)-linear squaring x -> x^2 in AES GF(2^8) on 8 bit-tags.
// Basis squares mod x^8 + x^4 + x^3 + x + 1:
// 1->1, x->x^2, x^2->x^4, x^3->x^6, x^4->x^4+x^3+x+1, x^5->x^6+x^5+x^3+x^2,
// x^6->x^7+x^5+x^3+x+1, x^7->x^7+x^4+x^3+x.
func gf256SqBits(in [8]voleith.Elem) [8]voleith.Elem {
	return [8]voleith.Elem{
		xorElem(xorElem(in[0], in[4]), in[6]),
		xorElem(xorElem(in[4], in[6]), in[7]),
		xorElem(in[1], in[5]),
		xorElem(xorElem(xorElem(in[4], in[5]), in[6]), in[7]),
		xorElem(xorElem(in[2], in[4]), in[7]),
		xorElem(in[5], in[6]),
		xorElem(in[3], in[5]),
		xorElem(in[6], in[7]),
	}
}

func xorElem(a, b voleith.Elem) voleith.Elem {
	return voleith.Elem{a[0] ^ b[0], a[1] ^ b[1], a[2] ^ b[2], a[3] ^ b[3]}
}

func xorByteBits(a, b [8]voleith.Elem) [8]voleith.Elem {
	var out [8]voleith.Elem
	for i := range 8 {
		out[i] = xorElem(a[i], b[i])
	}
	return out
}

func constByteBits(val byte, delta voleith.Elem) [8]voleith.Elem {
	var out [8]voleith.Elem
	for i := range 8 {
		if (val>>i)&1 == 1 {
			out[i] = delta
		}
	}
	return out
}

// mul2Bits computes GF(2)-linear multiplication by X (0x02) mod x^8 + x^4 + x^3 + x + 1 on 8 bit-tags.
func mul2Bits(a [8]voleith.Elem) [8]voleith.Elem {
	return [8]voleith.Elem{
		a[7],
		xorElem(a[0], a[7]),
		a[1],
		xorElem(a[2], a[7]),
		xorElem(a[3], a[7]),
		a[4],
		a[5],
		a[6],
	}
}

func mixColumnBits(col [4][8]voleith.Elem) [4][8]voleith.Elem {
	t01 := xorByteBits(col[0], col[1])
	t23 := xorByteBits(col[2], col[3])
	all := xorByteBits(t01, t23)
	m0 := mul2Bits(t01)
	m1 := mul2Bits(xorByteBits(col[1], col[2]))
	m2 := mul2Bits(t23)
	m3 := mul2Bits(xorByteBits(col[3], col[0]))
	return [4][8]voleith.Elem{
		xorByteBits(col[0], xorByteBits(m0, all)),
		xorByteBits(col[1], xorByteBits(m1, all)),
		xorByteBits(col[2], xorByteBits(m2, all)),
		xorByteBits(col[3], xorByteBits(m3, all)),
	}
}

// computeAESWitness executes AES key schedule + OWF encryption on k and x, recording
// the exact witness bytes: k || ks_sbox_invs || enc_sbox_invs.
func computeAESWitness(p Parameters, k, x []byte) (witness, y []byte) {
	w, ksInvs := expandPlainKeySchedule(p, k)
	defer clearBytes(w)
	defer clearBytes(ksInvs)
	y, encInvs := encryptPlainBlocks(p, w, x)
	defer clearBytes(encInvs)
	witness = make([]byte, 0, p.voleCfg().WitnessBits/8)
	witness = append(witness, k...)
	witness = append(witness, ksInvs...)
	witness = append(witness, encInvs...)
	return witness, y
}

func subWordInvs(tmp *[4]byte, invs *[]byte) {
	for j := range 4 {
		inv := voleith.GF256Inv(tmp[j])
		*invs = append(*invs, inv)
		tmp[j] = aesAffineByte(inv)
	}
}

func expandPlainKeySchedule(p Parameters, k []byte) (w, ksInvs []byte) {
	nk := p.keyBytes / 4
	totalWords := 4 * (p.rounds + 1)
	w = make([]byte, 4*totalWords)
	copy(w[:p.keyBytes], k)

	ksInvs = make([]byte, 0, p.ksSBoxes)
	for i := nk; i < totalWords; i++ {
		var tmp [4]byte
		copy(tmp[:], w[(i-1)*4:i*4])
		if i%nk == 0 {
			tmp = [4]byte{tmp[1], tmp[2], tmp[3], tmp[0]}
			subWordInvs(&tmp, &ksInvs)
			tmp[0] ^= aesRcon[i/nk]
		} else if nk > 6 && i%nk == 4 {
			subWordInvs(&tmp, &ksInvs)
		}
		for j := range 4 {
			w[i*4+j] = w[(i-nk)*4+j] ^ tmp[j]
		}
	}
	return w, ksInvs
}

func encryptPlainBlocks(p Parameters, w, x []byte) (y, encInvs []byte) {
	y = make([]byte, p.blocks*16)
	encInvs = make([]byte, 0, p.blocks*p.rounds*16)
	for blk := range p.blocks {
		var st [16]byte
		copy(st[:], x[blk*16:(blk+1)*16])
		for i := range 16 {
			st[i] ^= w[i]
		}
		for r := 1; r <= p.rounds; r++ {
			for i := range 16 {
				inv := voleith.GF256Inv(st[i])
				encInvs = append(encInvs, inv)
				st[i] = aesAffineByte(inv)
			}
			shiftRowsPlain(&st)
			if r < p.rounds {
				mixColumnsPlain(&st)
			}
			rk := w[r*16 : (r+1)*16]
			for i := range 16 {
				st[i] ^= rk[i]
			}
		}
		copy(y[blk*16:(blk+1)*16], st[:])
	}
	return y, encInvs
}

func shiftRowsPlain(s *[16]byte) {
	s[1], s[5], s[9], s[13] = s[5], s[9], s[13], s[1]
	s[2], s[6], s[10], s[14] = s[10], s[14], s[2], s[6]
	s[3], s[7], s[11], s[15] = s[15], s[3], s[7], s[11]
}

func mixColumnsPlain(s *[16]byte) {
	for c := range 4 {
		o := c * 4
		a0, a1, a2, a3 := s[o], s[o+1], s[o+2], s[o+3]
		all := a0 ^ a1 ^ a2 ^ a3
		s[o] = a0 ^ voleith.GF256Mul(a0^a1, 2) ^ all
		s[o+1] = a1 ^ voleith.GF256Mul(a1^a2, 2) ^ all
		s[o+2] = a2 ^ voleith.GF256Mul(a2^a3, 2) ^ all
		s[o+3] = a3 ^ voleith.GF256Mul(a3^a0, 2) ^ all
	}
}

// authByte holds either (Val, Tag) for prover or Q-bits for verifier.
type authByte struct {
	val  byte // used by prover only
	bits [8]voleith.Elem
}

type circuitRunner struct {
	p      Parameters
	field  voleith.Field
	prover *voleith.ProverState
	verif  *voleith.VerifierState
	delta  voleith.Elem
}

func (cr *circuitRunner) isProver() bool { return cr.prover != nil }

func (cr *circuitRunner) loadWitnessByte(byteIdx int) authByte {
	var ab authByte
	if cr.isProver() {
		ab.val = cr.prover.W[byteIdx]
		copy(ab.bits[:], cr.prover.VTags[byteIdx*8:(byteIdx+1)*8])
	} else {
		copy(ab.bits[:], cr.verif.QTags[byteIdx*8:(byteIdx+1)*8])
	}
	return ab
}

func (cr *circuitRunner) xor(a, b authByte) authByte {
	return authByte{val: a.val ^ b.val, bits: xorByteBits(a.bits, b.bits)}
}

func (cr *circuitRunner) xorConst(a authByte, c byte) authByte {
	if cr.isProver() {
		return authByte{val: a.val ^ c, bits: a.bits}
	}
	return authByte{bits: xorByteBits(a.bits, constByteBits(c, cr.delta))}
}

func (cr *circuitRunner) affine(b authByte) authByte {
	return authByte{
		val:  aesAffineByte(b.val),
		bits: aesAffineBits(b.bits, cr.delta, !cr.isProver()),
	}
}

func (cr *circuitRunner) sq(a authByte) authByte {
	return authByte{
		val:  voleith.GF256Mul(a.val, a.val),
		bits: gf256SqBits(a.bits),
	}
}

func (cr *circuitRunner) lift(a authByte) (voleith.ValTag, voleith.Elem) {
	tag := cr.field.LiftBits(a.bits)
	if cr.isProver() {
		return voleith.ValTag{Val: cr.field.EmbedByte(a.val), Tag: tag}, voleith.Elem{}
	}
	return voleith.ValTag{}, tag
}

// checkSBox enforces a^2*b + a == 0 AND b^2*a + b == 0 in GF(2^8), uniquely forcing b = inv(a).
func (cr *circuitRunner) checkSBox(a, b authByte) {
	a2 := cr.sq(a)
	b2 := cr.sq(b)
	if cr.isProver() {
		va, _ := cr.lift(a)
		vb, _ := cr.lift(b)
		va2, _ := cr.lift(a2)
		vb2, _ := cr.lift(b2)
		cr.prover.AddQuad(va2, vb, va)
		cr.prover.AddQuad(vb2, va, vb)
		return
	}
	_, qa := cr.lift(a)
	_, qb := cr.lift(b)
	_, qa2 := cr.lift(a2)
	_, qb2 := cr.lift(b2)
	cr.verif.AddQuad(qa2, qb, qa)
	cr.verif.AddQuad(qb2, qa, qb)
}

func (cr *circuitRunner) checkEqualConst(a authByte, want byte) {
	diff := cr.xorConst(a, want)
	if cr.isProver() {
		vd, _ := cr.lift(diff)
		cr.prover.AddLinear(vd)
		return
	}
	_, qd := cr.lift(diff)
	cr.verif.AddLinear(qd)
}

func (cr *circuitRunner) evalAESCircuit(x, y []byte) {
	p := cr.p
	rk, nextIdx := cr.expandAuthKeySchedule()
	for blk := range p.blocks {
		nextIdx = cr.evalAESBlock(rk, nextIdx, x[blk*16:(blk+1)*16], y[blk*16:(blk+1)*16])
	}
}

func (cr *circuitRunner) expandAuthKeySchedule() ([]authByte, int) {
	p := cr.p
	nk := p.keyBytes / 4
	totalWords := 4 * (p.rounds + 1)
	rk := make([]authByte, 4*totalWords)
	for i := range p.keyBytes {
		rk[i] = cr.loadWitnessByte(i)
	}
	wIdx := p.keyBytes
	for i := nk; i < totalWords; i++ {
		var tmp [4]authByte
		copy(tmp[:], rk[(i-1)*4:i*4])
		if i%nk == 0 {
			tmp = [4]authByte{tmp[1], tmp[2], tmp[3], tmp[0]}
			for j := range 4 {
				b := cr.loadWitnessByte(wIdx)
				wIdx++
				cr.checkSBox(tmp[j], b)
				tmp[j] = cr.affine(b)
			}
			tmp[0] = cr.xorConst(tmp[0], aesRcon[i/nk])
		} else if nk > 6 && i%nk == 4 {
			for j := range 4 {
				b := cr.loadWitnessByte(wIdx)
				wIdx++
				cr.checkSBox(tmp[j], b)
				tmp[j] = cr.affine(b)
			}
		}
		for j := range 4 {
			rk[i*4+j] = cr.xor(rk[(i-nk)*4+j], tmp[j])
		}
	}
	return rk, wIdx
}

func (cr *circuitRunner) evalAESBlock(rk []authByte, wIdx int, xBlk, yBlk []byte) int {
	var st [16]authByte
	for i := range 16 {
		st[i] = cr.xorConst(rk[i], xBlk[i])
	}
	for r := 1; r <= cr.p.rounds; r++ {
		for i := range 16 {
			b := cr.loadWitnessByte(wIdx)
			wIdx++
			cr.checkSBox(st[i], b)
			st[i] = cr.affine(b)
		}
		st[1], st[5], st[9], st[13] = st[5], st[9], st[13], st[1]
		st[2], st[6], st[10], st[14] = st[10], st[14], st[2], st[6]
		st[3], st[7], st[11], st[15] = st[15], st[3], st[7], st[11]
		if r < cr.p.rounds {
			cr.mixColumnsAuth(&st)
		}
		rkOff := r * 16
		for i := range 16 {
			st[i] = cr.xor(st[i], rk[rkOff+i])
		}
	}
	for i := range 16 {
		cr.checkEqualConst(st[i], yBlk[i])
	}
	return wIdx
}

func (cr *circuitRunner) mixColumnsAuth(st *[16]authByte) {
	for c := range 4 {
		o := c * 4
		bitsIn := [4][8]voleith.Elem{st[o].bits, st[o+1].bits, st[o+2].bits, st[o+3].bits}
		bitsOut := mixColumnBits(bitsIn)
		a0, a1, a2, a3 := st[o].val, st[o+1].val, st[o+2].val, st[o+3].val
		all := a0 ^ a1 ^ a2 ^ a3
		vals := [4]byte{
			a0 ^ voleith.GF256Mul(a0^a1, 2) ^ all,
			a1 ^ voleith.GF256Mul(a1^a2, 2) ^ all,
			a2 ^ voleith.GF256Mul(a2^a3, 2) ^ all,
			a3 ^ voleith.GF256Mul(a3^a0, 2) ^ all,
		}
		for i := range 4 {
			st[o+i] = authByte{val: vals[i], bits: bitsOut[i]}
		}
	}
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

// PublicKey is an immutable FAEST AES-OWF public key (x || y).
type PublicKey struct {
	params Parameters
	raw    []byte
}

func NewPublicKey(p Parameters, encoded []byte) (*PublicKey, error) {
	if !p.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	if len(encoded) != p.PublicKeySize() {
		return nil, pqc.ErrInvalidKey
	}
	return &PublicKey{params: p, raw: append([]byte(nil), encoded...)}, nil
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

// PrivateKey is a FAEST AES-OWF signing key implementing crypto.Signer and crypto.MessageSigner.
type PrivateKey struct {
	mu sync.RWMutex
	// +checklocks:mu
	destroyed bool
	params    Parameters
	pub       *PublicKey
	// +checklocks:mu
	key []byte // AES key k
	// +checklocks:mu
	x []byte // OWF input block(s)
}

func GenerateKey(p Parameters) (*PrivateKey, error) {
	if !p.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	raw := make([]byte, p.PrivateKeySize())
	if _, err := rand.Read(raw); err != nil {
		return nil, err
	}
	defer clearBytes(raw)
	return NewPrivateKey(p, raw)
}

func NewPrivateKey(p Parameters, raw []byte) (*PrivateKey, error) {
	if !p.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	if len(raw) != p.PrivateKeySize() {
		return nil, pqc.ErrInvalidKey
	}
	k := append([]byte(nil), raw[:p.keyBytes]...)
	x := append([]byte(nil), raw[p.keyBytes:]...)
	blk, err := aes.NewCipher(k)
	if err != nil {
		clearBytes(k)
		return nil, pqc.ErrInvalidKey
	}
	y := make([]byte, p.blocks*16)
	for i := range p.blocks {
		blk.Encrypt(y[i*16:(i+1)*16], x[i*16:(i+1)*16])
	}
	pkRaw := append(append([]byte(nil), x...), y...)
	return &PrivateKey{
		params: p,
		pub:    &PublicKey{params: p, raw: pkRaw},
		key:    k,
		x:      x,
	}, nil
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

// Bytes returns a fresh copy of the raw FAEST private key (k || x).
func (sk *PrivateKey) Bytes() ([]byte, error) {
	if sk == nil || !sk.params.valid() {
		return nil, pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed {
		return nil, pqc.ErrKeyDestroyed
	}
	if sk.pub == nil {
		return nil, pqc.ErrInvalidKey
	}
	out := make([]byte, 0, sk.params.PrivateKeySize())
	out = append(out, sk.key...)
	return append(out, sk.x...), nil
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
	clearBytes(sk.key)
	clearBytes(sk.x)
	sk.key = nil
	sk.x = nil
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
	a, errA := sk.Bytes()
	b, errB := other.Bytes()
	defer clearBytes(a)
	defer clearBytes(b)
	return errA == nil && errB == nil && len(a) > 0 && len(b) > 0 && subtle.ConstantTimeCompare(a, b) == 1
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

	xIn := sk.x
	witness, y := computeAESWitness(sk.params, sk.key, xIn)
	defer clearBytes(witness)
	vc := sk.params.voleCfg()
	in := voleith.ProveInput{Mu: mu, Rho: rho, Witness: witness}
	proof := voleith.Prove(vc, in, func(ps *voleith.ProverState) {
		cr := &circuitRunner{p: sk.params, field: vc.Field, prover: ps}
		cr.evalAESCircuit(xIn, y)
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
	_, _ = xof.Write(sk.key)
	_, _ = xof.Write(mu)
	_, _ = xof.Write(extra[:])
	_, _ = xof.Read(rho)
	clearBytes(extra[:])
	return rho, nil
}

// Verify checks a FAEST VOLEitH signature against pk, msg, and optional context.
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
	xLen := p.blocks * 16
	x, y := pk.raw[:xLen], pk.raw[xLen:]
	mu := hashMu(p, pk.raw, ctxStr, msg)
	vc := p.voleCfg()
	ok := voleith.Verify(vc, mu, sig, func(vs *voleith.VerifierState) {
		cr := &circuitRunner{p: p, field: vc.Field, verif: vs, delta: vs.Delta}
		cr.evalAESCircuit(x, y)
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
