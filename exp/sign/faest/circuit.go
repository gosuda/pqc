package faest

import (
	"runtime"

	"gosuda.org/pqc/exp/internal/slicealias"
	"gosuda.org/pqc/exp/internal/subtleext"
	"gosuda.org/pqc/exp/internal/voleith"
)

var aesRcon = [11]byte{0x00, 0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80, 0x1B, 0x36}

// aesAffineBits computes bit i of AES affine transform A*b ^ 0x63 from 8 input bits.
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
		mask := uint64(0) - uint64((val>>uint(i))&1)
		out[i] = voleith.Elem{delta[0] & mask, delta[1] & mask, delta[2] & mask, delta[3] & mask}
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
func computeAESWitness(p Parameters, k, x []byte) (witness, y []byte, ok bool) {
	spec, okS := faestParamSpecForID(p.id)
	if !okS {
		return nil, nil, false
	}
	lay, okL := faestComputeLayout(spec)
	if !okL {
		return nil, nil, false
	}
	w, ksInvs, okKS := expandPlainKeySchedule(p, k)
	defer subtleext.ClearBytes(w)
	defer subtleext.ClearBytes(ksInvs)
	if !okKS {
		return nil, nil, false
	}
	y, encInvs, okEnc := encryptPlainBlocks(p, w, x)
	defer subtleext.ClearBytes(encInvs)
	if !okEnc {
		return nil, nil, false
	}
	witness = make([]byte, 0, lay.witnessBytes)
	witness = append(witness, k...)
	witness = append(witness, ksInvs...)
	witness = append(witness, encInvs...)
	if len(witness) != int(lay.witnessBytes) {
		subtleext.ClearBytes(witness)
		return nil, nil, false
	}
	return witness, y, true
}

func subWordInvs(tmp *[4]byte, invs *[]byte) {
	for j := range 4 {
		inv := voleith.GF256Inv(tmp[j])
		*invs = append(*invs, inv)
		tmp[j] = aesAffineByte(inv)
	}
}

type plainKSState struct {
	w      []byte
	ksInvs []byte
	nk     int32
	tmp    [4]byte
}

func (s *plainKSState) step(i int, act faestKSAction) {
	copy(s.tmp[:], s.w[(i-1)*4:i*4])
	if act.subRot {
		s.tmp = [4]byte{s.tmp[1], s.tmp[2], s.tmp[3], s.tmp[0]}
		subWordInvs(&s.tmp, &s.ksInvs)
		s.tmp[0] ^= aesRcon[act.useRconIdx]
	} else if act.subOnly {
		subWordInvs(&s.tmp, &s.ksInvs)
	}
	for j := range 4 {
		s.w[i*4+j] = s.w[(i-int(s.nk))*4+j] ^ s.tmp[j]
	}
}

func expandPlainKeySchedule(p Parameters, k []byte) (w, ksInvs []byte, ok bool) {
	spec, okS := faestParamSpecForID(p.id)
	if !okS {
		return nil, nil, false
	}
	lay, okL := faestComputeLayout(spec)
	if !okL || len(k) != int(spec.keyBytes) {
		return nil, nil, false
	}
	st := plainKSState{
		w:      make([]byte, lay.rkBytes),
		ksInvs: make([]byte, 0, spec.ksSBoxes),
		nk:     lay.nk,
	}
	defer subtleext.ClearBytes(st.tmp[:])
	copy(st.w[:spec.keyBytes], k)

	cur := faestKSCursor{nk: lay.nk, rem: 0, rconIdx: 1}
	for i := int(lay.nk); i < int(lay.totalWords); i++ {
		nextCur, act, stepOK := faestStepKeySchedule(cur)
		if !stepOK {
			subtleext.ClearBytes(st.w)
			subtleext.ClearBytes(st.ksInvs)
			return nil, nil, false
		}
		st.step(i, act)
		cur = nextCur
	}
	if len(st.ksInvs) != int(spec.ksSBoxes) {
		subtleext.ClearBytes(st.w)
		subtleext.ClearBytes(st.ksInvs)
		return nil, nil, false
	}
	return st.w, st.ksInvs, true
}

type plainBlockCtx struct {
	spec faestParamSpec
	w    []byte
}

func encryptPlainBlocks(p Parameters, w, x []byte) (y, encInvs []byte, ok bool) {
	spec, okS := faestParamSpecForID(p.id)
	if !okS {
		return nil, nil, false
	}
	lay, okL := faestComputeLayout(spec)
	if !okL || len(w) != int(lay.rkBytes) || len(x) != int(spec.blocks)*faestBlockSize {
		return nil, nil, false
	}
	y = make([]byte, int(spec.blocks)*faestBlockSize)
	encInvs = make([]byte, 0, lay.encSBoxes)
	ctx := plainBlockCtx{spec: spec, w: w}
	for blk := range int(spec.blocks) {
		bLo, bHi, bOK := faestBlockSliceBounds(spec, blk)
		if !bOK {
			subtleext.ClearBytes(encInvs)
			return nil, nil, false
		}
		var blkOK bool
		encInvs, blkOK = encryptPlainSingleBlock(ctx, x[bLo:bHi], y[bLo:bHi], encInvs)
		if !blkOK {
			subtleext.ClearBytes(encInvs)
			return nil, nil, false
		}
	}
	return y, encInvs, true
}

func xorRoundKeyPlain(ctx plainBlockCtx, r int, st *[faestBlockSize]byte) bool {
	rkLo, rkHi, rkOK := faestRoundKeySliceBounds(ctx.spec, r)
	if !rkOK || rkHi > len(ctx.w) {
		return false
	}
	stSlice := st[:]
	rk := ctx.w[rkLo:rkHi]
	if slicealias.AnyOverlap(stSlice, rk) {
		return false
	}
	return faestXORBlock16((*[faestBlockSize]byte)(stSlice), rk)
}

func encryptPlainSingleBlock(ctx plainBlockCtx, xBlk, yBlk, encInvs []byte) ([]byte, bool) {
	var st [faestBlockSize]byte
	defer subtleext.ClearBytes(st[:])
	copy(st[:], xBlk)
	if !xorRoundKeyPlain(ctx, 0, &st) {
		return encInvs, false
	}
	rounds := int(ctx.spec.rounds)
	for r := 1; r <= rounds; r++ {
		for i := range faestBlockSize {
			inv := voleith.GF256Inv(st[i])
			encInvs = append(encInvs, inv)
			st[i] = aesAffineByte(inv)
		}
		shiftRowsPlain(&st)
		if r < rounds {
			mixColumnsPlain(&st)
		}
		if !xorRoundKeyPlain(ctx, r, &st) {
			return encInvs, false
		}
	}
	copy(yBlk, st[:])
	return encInvs, true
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
	spec   faestParamSpec
	field  voleith.Field
	prover *voleith.ProverState
	verif  *voleith.VerifierState
	delta  voleith.Elem
}

func (cr *circuitRunner) isProver() bool { return cr.prover != nil }

func (cr *circuitRunner) loadWitnessByte(byteIdx int) (authByte, bool) {
	var ab authByte
	if !faestWitnessByteOffset(cr.spec, byteIdx) {
		return ab, false
	}
	bitLo := byteIdx * 8
	bitHi := bitLo + 8
	if cr.isProver() {
		if byteIdx >= len(cr.prover.W) || bitHi > len(cr.prover.VTags) {
			return ab, false
		}
		ab.val = cr.prover.W[byteIdx]
		copy(ab.bits[:], cr.prover.VTags[bitLo:bitHi])
		return ab, true
	}
	if cr.verif == nil || bitHi > len(cr.verif.QTags) {
		return ab, false
	}
	copy(ab.bits[:], cr.verif.QTags[bitLo:bitHi])
	return ab, true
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

func (cr *circuitRunner) evalAESCircuit(x, y []byte) bool {
	spec, ok := faestParamSpecForID(cr.p.id)
	if !ok || len(x) != int(spec.blocks)*faestBlockSize || len(y) != int(spec.blocks)*faestBlockSize {
		return false
	}
	cr.spec = spec
	rk, nextIdx, okKS := cr.expandAuthKeySchedule()
	defer clearAuthBytes(rk)
	if !okKS {
		return false
	}
	for blk := range int(spec.blocks) {
		bLo, bHi, bOK := faestBlockSliceBounds(spec, blk)
		if !bOK {
			return false
		}
		var blkOK bool
		nextIdx, blkOK = cr.evalAESBlock(rk, nextIdx, x[bLo:bHi], y[bLo:bHi])
		if !blkOK {
			return false
		}
	}
	return true
}

func (cr *circuitRunner) subAuthWord(tmp *[4]authByte, wIdx int32) (int32, bool) {
	for j := range 4 {
		b, ok := cr.loadWitnessByte(int(wIdx))
		if !ok {
			return 0, false
		}
		wIdx++
		cr.checkSBox(tmp[j], b)
		tmp[j] = cr.affine(b)
	}
	return wIdx, true
}

type authKSState struct {
	cr   *circuitRunner
	rk   []authByte
	nk   int32
	wIdx int32
	tmp  [4]authByte
}

func (s *authKSState) step(i int, act faestKSAction) bool {
	copy(s.tmp[:], s.rk[(i-1)*4:i*4])
	if act.subRot {
		s.tmp = [4]authByte{s.tmp[1], s.tmp[2], s.tmp[3], s.tmp[0]}
		var ok bool
		s.wIdx, ok = s.cr.subAuthWord(&s.tmp, s.wIdx)
		if !ok {
			return false
		}
		s.tmp[0] = s.cr.xorConst(s.tmp[0], aesRcon[act.useRconIdx])
	} else if act.subOnly {
		var ok bool
		s.wIdx, ok = s.cr.subAuthWord(&s.tmp, s.wIdx)
		if !ok {
			return false
		}
	}
	for j := range 4 {
		s.rk[i*4+j] = s.cr.xor(s.rk[(i-int(s.nk))*4+j], s.tmp[j])
	}
	return true
}

func (cr *circuitRunner) expandAuthKeySchedule() ([]authByte, int, bool) {
	lay, okL := faestComputeLayout(cr.spec)
	if !okL {
		return nil, 0, false
	}
	st := authKSState{
		cr:   cr,
		rk:   make([]authByte, lay.rkBytes),
		nk:   lay.nk,
		wIdx: cr.spec.keyBytes,
	}
	defer clearAuthBytes(st.tmp[:])
	for i := range int(cr.spec.keyBytes) {
		b, okW := cr.loadWitnessByte(i)
		if !okW {
			clearAuthBytes(st.rk)
			return nil, 0, false
		}
		st.rk[i] = b
	}
	cur := faestKSCursor{nk: lay.nk, rem: 0, rconIdx: 1}
	for i := int(lay.nk); i < int(lay.totalWords); i++ {
		nextCur, act, stepOK := faestStepKeySchedule(cur)
		if !stepOK || !st.step(i, act) {
			clearAuthBytes(st.rk)
			return nil, 0, false
		}
		cur = nextCur
	}
	return st.rk, int(st.wIdx), true
}

func (cr *circuitRunner) evalAESRound(rk []authByte, st *[faestBlockSize]authByte, r, wIdx int) (int, bool) {
	for i := range faestBlockSize {
		b, okW := cr.loadWitnessByte(wIdx)
		if !okW {
			return 0, false
		}
		wIdx++
		cr.checkSBox(st[i], b)
		st[i] = cr.affine(b)
	}
	st[1], st[5], st[9], st[13] = st[5], st[9], st[13], st[1]
	st[2], st[6], st[10], st[14] = st[10], st[14], st[2], st[6]
	st[3], st[7], st[11], st[15] = st[15], st[3], st[7], st[11]
	if r < int(cr.spec.rounds) {
		cr.mixColumnsAuth(st)
	}
	rkOff, rkHi, rkOK := faestRoundKeySliceBounds(cr.spec, r)
	if !rkOK || rkHi > len(rk) {
		return 0, false
	}
	for i := range faestBlockSize {
		st[i] = cr.xor(st[i], rk[rkOff+i])
	}
	return wIdx, true
}

func (cr *circuitRunner) evalAESBlock(rk []authByte, wIdx int, xBlk, yBlk []byte) (int, bool) {
	var st [faestBlockSize]authByte
	defer clearAuthBytes(st[:])
	rk0Off, rk0Hi, rk0OK := faestRoundKeySliceBounds(cr.spec, 0)
	if !rk0OK || rk0Hi > len(rk) {
		return 0, false
	}
	for i := range faestBlockSize {
		st[i] = cr.xorConst(rk[rk0Off+i], xBlk[i])
	}
	for r := 1; r <= int(cr.spec.rounds); r++ {
		var okR bool
		wIdx, okR = cr.evalAESRound(rk, &st, r, wIdx)
		if !okR {
			return 0, false
		}
	}
	for i := range faestBlockSize {
		cr.checkEqualConst(st[i], yBlk[i])
	}
	return wIdx, true
}

//go:noinline
func clearAuthBytes(s []authByte) {
	clear(s)
	runtime.KeepAlive(s)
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
