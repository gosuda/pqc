package sntrup

import (
	"math/bits"

	"gosuda.org/pqc/conservative/internal/kernels"
	"gosuda.org/pqc/conservative/internal/subtleext"
)

const (
	jumpDivBase = 160
	nttMaxN     = 4096
	// 62-bit NTT prime P = 2^62 - 18*2^32 + 1 (4*P < 2^64, 2^32 | (P-1), P/2 >> max convolution 4e10).
	nttP       = uint64(0x3FFFFFEE00000001)
	nttTwoP    = uint64(0x7FFFFFDC00000002)
	nttHalfP   = uint64(0x1FFFFFF700000001)
	nttPInv    = uint64(0xC000001200000001) // P^(-1) mod 2^64
	nttR       = uint64(0x00000047FFFFFFFC) // 2^64 mod P
	nttR3      = uint64(0x32F96D91F99B8BBF) // 2^192 mod P
	nttW4096M  = uint64(0x30C6396DC05CBB19) // primitive 4096-th root * R mod P
	nttWI4096M = uint64(0x24F7405DE7C874F0) // inverse 4096-th root * R mod P
	nttW2048M  = uint64(0x2FBA1D1D1AD808AF) // primitive 2048-th root * R mod P
	nttWI2048M = uint64(0x26B1AEC649D2FA8D) // inverse 2048-th root * R mod P
	nttW4M     = uint64(0x17368EC9F48D7899) // primitive 4-th root * R mod P
	nttWI4M    = uint64(0x28C971240B728768) // inverse 4-th root * R mod P
)

type fqCfg struct {
	q      int64
	m      int64
	q12    int64
	q12i16 int16
}

func makeFqCfg(p Parameters) fqCfg {
	switch p.id {
	case paramID761:
		return fqCfg{q: 4591, m: 239492840, q12: 2295, q12i16: 2295}
	case paramID1013:
		return fqCfg{q: 7177, m: 153199335, q12: 3588, q12i16: 3588}
	default:
		return fqCfg{q: 7879, m: 139549642, q12: 3939, q12i16: 3939}
	}
}

// reduce64 reduces v (|v| <= 4e10) into [-q12, +q12] mod q in constant time without hardware DIV.
// After step 1, |v| <= 43000 << 3.37e8, so step 2 lands strictly in [-q12, +q12].
//
//ct:strict
//go:noinline
func (c fqCfg) reduce64(v int64) int16 {
	v -= ((v*c.m + (1 << 39)) >> 40) * c.q
	qhat := (v*c.m + (1 << 39)) >> 40
	return int16((v-qhat*c.q+c.q12)&0x7FFF) - c.q12i16
}

// nttReduce2P maps s in [0, 4*P) into [0, 2*P) without carry flags or branches.
//
//ct:strict
//go:noinline
func nttReduce2P(s uint64) uint64 {
	d := s - nttTwoP
	mask := uint64(0) - (d >> 63)
	return d + (nttTwoP & mask)
}

// nttSub2P maps u - v for u, v in [0, 2*P) into [0, 2*P) without carry flags or branches.
//
//ct:strict
//go:noinline
func nttSub2P(u, v uint64) uint64 {
	d := u - v
	mask := uint64(0) - (d >> 63)
	return d + (nttTwoP & mask)
}

// nttCanon maps v in [0, 2*P) into [0, P) without branches.
//
//ct:strict
//go:noinline
func nttCanon(v uint64) uint64 {
	d := v - nttP
	mask := uint64(0) - (d >> 63)
	return d + (nttP & mask)
}

// nttMontMul computes (a * b * 2^(-64)) mod P in (0, 2*P) for a*b < 4*P^2 < P*2^64.
// Exact for both (a, b in [0, 2*P)) and (a in [0, 4*P), b in [0, P)) with zero carry chains.
//
//ct:strict
//go:noinline
func nttMontMul(a, b uint64) uint64 {
	hi, lo := bits.Mul64(a, b)
	m := lo * nttPInv
	mHi, _ := bits.Mul64(m, nttP)
	return hi - mHi + nttP
}

//ct:strict
//go:noinline
func i16ToNTT(v int16) uint64 {
	v32 := int32(v)
	sign := v32 >> 31
	abs := uint64(((v32 ^ sign) - sign) & 0xFFFF)
	mask := uint64(0) - uint64(sign&1)
	return (abs & ^mask) | ((nttP - abs) & mask)
}

//ct:strict
//go:noinline
func nttToI64(x uint64) int64 {
	x = nttCanon(x)
	neg := 1 ^ ((x - nttHalfP) >> 63)
	mask := uint64(0) - neg
	absU := (x & ^mask) | ((nttP - x) & mask)
	absI := int64(absU & 0x0000FFFFFFFFFFFF)
	sMask := int64(0) - int64(neg&1)
	return (absI ^ sMask) - sMask
}

type nttCtx struct {
	fwdTw []uint64
	invTw []uint64
	buf   [7][]uint64
}

func takeU64(s []uint64, n int) (head, tail []uint64, ok bool) {
	if n < 0 || len(s) < n {
		return nil, nil, false
	}
	return s[:n], s[n:], true
}

func fillHalfTwiddles(dst, prev []uint64) {
	for i := range dst {
		if len(prev) < 2 {
			break
		}
		dst[i] = prev[0]
		prev = prev[2:]
	}
}

func takeStageTw(tw []uint64, m int) ([]uint64, bool) {
	tw2m, _, ok0 := takeU64(tw, 2*m)
	if !ok0 {
		return nil, false
	}
	_, stageTw, ok1 := takeU64(tw2m, m)
	return stageTw, ok1
}

func takeHalfTwiddles(tw []uint64, m int) (cur, prev []uint64, ok bool) {
	tw2m, _, ok0 := takeU64(tw, 2*m)
	lo, p, ok1 := takeU64(tw2m, m)
	_, c, ok2 := takeU64(lo, m>>1)
	return c, p, ok0 && ok1 && ok2
}

func initNTTTwiddles(tw []uint64, wTopM uint64, maxN int) {
	if maxN < 4 || maxN > nttMaxN {
		return
	}
	m := maxN >> 1
	tail, ok := takeStageTw(tw, m)
	if !ok {
		return
	}
	w := nttR
	for j := range tail {
		tail[j] = nttCanon(w)
		w = nttMontMul(w, wTopM)
	}
	for m >= 8 && m <= nttMaxN/2 {
		cur, prev, okH := takeHalfTwiddles(tw, m)
		if !okH {
			break
		}
		fillHalfTwiddles(cur, prev)
		m >>= 1
	}
}

func initNTTCtx(ntt *nttCtx, maxN int) {
	if maxN <= 2048 {
		initNTTTwiddles(ntt.fwdTw, nttW2048M, 2048)
		initNTTTwiddles(ntt.invTw, nttWI2048M, 2048)
		return
	}
	initNTTTwiddles(ntt.fwdTw, nttW4096M, nttMaxN)
	initNTTTwiddles(ntt.invTw, nttWI4096M, nttMaxN)
}

//ct:strict
//go:noinline
func nttButterflyFwd(u, v, tw uint64) (lo, hi uint64) {
	return nttReduce2P(u + v), nttMontMul(u+nttTwoP-v, tw)
}

//ct:strict
//go:noinline
func nttButterflyInv(u, v, tw uint64) (lo, hi uint64) {
	t := nttMontMul(v, tw)
	return nttReduce2P(u + t), nttSub2P(u, t)
}

func nttStageFwd(a, tw []uint64, m int) {
	if m < 4 || m > nttMaxN/2 {
		return
	}
	tws, _, okT := takeU64(tw, m)
	if !okT {
		return
	}
	for len(a) >= m {
		lo, rem := a[:m], a[m:]
		if len(rem) < m || len(tws) != len(lo) {
			break
		}
		hi := rem[:m]
		for j := range lo {
			lo[j], hi[j] = nttButterflyFwd(lo[j], hi[j], tws[j])
		}
		a = rem[m:]
	}
}

func nttStageInv(a, tw []uint64, m int) {
	if m < 4 || m > nttMaxN/2 {
		return
	}
	tws, _, okT := takeU64(tw, m)
	if !okT {
		return
	}
	for len(a) >= m {
		lo, rem := a[:m], a[m:]
		if len(rem) < m || len(tws) != len(lo) {
			break
		}
		hi := rem[:m]
		for j := range lo {
			lo[j], hi[j] = nttButterflyInv(lo[j], hi[j], tws[j])
		}
		a = rem[m:]
	}
}

// nttR4BlockFwd fuses DIF stages m=2 and m=1 on one 4-element block in constant time.
//
//ct:strict
//go:noinline
func nttR4BlockFwd(a *[4]uint64) {
	u0, u1, v0, v1 := a[0], a[1], a[2], a[3]
	t0 := nttReduce2P(u0 + v0)
	t1 := nttReduce2P(u1 + v1)
	t2 := nttSub2P(u0, v0)
	t3 := nttMontMul(u1+nttTwoP-v1, nttW4M)
	a[0] = nttReduce2P(t0 + t1)
	a[1] = nttSub2P(t0, t1)
	a[2] = nttReduce2P(t2 + t3)
	a[3] = nttSub2P(t2, t3)
}

// nttR4BlockInv fuses DIT stages m=1 and m=2 on one 4-element block in constant time.
//
//ct:strict
//go:noinline
func nttR4BlockInv(a *[4]uint64) {
	a0, a1, a2, a3 := a[0], a[1], a[2], a[3]
	t0 := nttReduce2P(a0 + a1)
	t1 := nttSub2P(a0, a1)
	t2 := nttReduce2P(a2 + a3)
	t3 := nttMontMul(a2+nttTwoP-a3, nttWI4M)
	a[0] = nttReduce2P(t0 + t2)
	a[1] = nttReduce2P(t1 + t3)
	a[2] = nttSub2P(t0, t2)
	a[3] = nttSub2P(t1, t3)
}

// nttStageR4Fwd fuses DIF stages m=2 and m=1 into one 4-element pass (1 mul per 4 elements).
func nttStageR4Fwd(a []uint64) {
	for len(a) >= 4 {
		nttR4BlockFwd((*[4]uint64)(a[:4]))
		a = a[4:]
	}
}

// nttStageR4Inv fuses DIT stages m=1 and m=2 into one 4-element pass (1 mul per 4 elements).
func nttStageR4Inv(a []uint64) {
	for len(a) >= 4 {
		nttR4BlockInv((*[4]uint64)(a[:4]))
		a = a[4:]
	}
}

func (ntt *nttCtx) fwd(a []uint64) {
	n := len(a)
	if n < 4 || n > nttMaxN {
		return
	}
	for m := n >> 1; m >= 4 && m <= nttMaxN/2; m >>= 1 {
		stageTw, ok := takeStageTw(ntt.fwdTw, m)
		if !ok {
			break
		}
		nttStageFwd(a, stageTw, m)
	}
	nttStageR4Fwd(a)
}

func (ntt *nttCtx) invUnscaled(a []uint64) {
	n := len(a)
	if n < 4 || n > nttMaxN {
		return
	}
	nttStageR4Inv(a)
	for m := 4; m < n && m <= nttMaxN/2; m <<= 1 {
		stageTw, ok := takeStageTw(ntt.invTw, m)
		if !ok {
			break
		}
		nttStageInv(a, stageTw, m)
	}
}

func nextPow2(x int) (int, uint8) {
	n := 4
	logN := uint8(2)
	for n < x && n < nttMaxN {
		n <<= 1
		logN++
	}
	return n, logN
}

func loadPolyNTT(dst []uint64, src []int16) {
	n := min(len(dst), len(src))
	d, s := dst[:n], src[:n]
	for i := range d {
		d[i] = i16ToNTT(s[i])
	}
	subtleext.ClearU64(dst[n:])
}

func (c fqCfg) storePolyNTTScaled(dst []int16, src []uint64, logN uint8) {
	if logN > 12 {
		return
	}
	invN := nttP - ((nttP - 1) >> logN)
	scale := nttCanon(nttMontMul(invN, nttR3))
	n := min(len(dst), len(src))
	d, s := dst[:n], src[:n]
	for i := range d {
		d[i] = c.reduce64(nttToI64(nttMontMul(s[i], scale)))
	}
}

func nttPointMul(dst, a, b []uint64) {
	n := min(len(dst), min(len(a), len(b)))
	d, as, bs := dst[:n], a[:n], b[:n]
	for i := range d {
		d[i] = nttMontMul(as[i], bs[i])
	}
}

func nttPointMulAcc(dst, a, b []uint64) {
	n := min(len(dst), min(len(a), len(b)))
	d, as, bs := dst[:n], a[:n], b[:n]
	for i := range d {
		d[i] = nttReduce2P(d[i] + nttMontMul(as[i], bs[i]))
	}
}

type rqMat2 struct {
	u []int16
	v []int16
	q []int16
	r []int16
}

func takeI16(s []int16, n int) (head, tail []int16, ok bool) {
	if n < 0 || len(s) < n {
		return nil, nil, false
	}
	return s[:n], s[n:], true
}

func splitRQMat2(buf []int16, mLen int) (m rqMat2, rem []int16, ok bool) {
	var ok1, ok2, ok3, ok4 bool
	m.u, rem, ok1 = takeI16(buf, mLen)
	m.v, rem, ok2 = takeI16(rem, mLen)
	m.q, rem, ok3 = takeI16(rem, mLen)
	m.r, rem, ok4 = takeI16(rem, mLen)
	return m, rem, ok1 && ok2 && ok3 && ok4
}

type rqBaseState struct {
	f [jumpDivBase]int16
	g [jumpDivBase]int16
	u [jumpDivBase + 1]int16
	v [jumpDivBase + 1]int16
	q [jumpDivBase + 1]int16
	r [jumpDivBase + 1]int16
}

//ct:strict
//go:noinline
func rqSwap160(a, b *[jumpDivBase]int16, swapMask int16) {
	for i := range 160 { // ct:public-loop
		d := (a[i] ^ b[i]) & swapMask
		a[i] ^= d
		b[i] ^= d
	}
}

//ct:strict
//go:noinline
func rqSwap161(a, b *[jumpDivBase + 1]int16, swapMask int16) {
	for i := range 161 { // ct:public-loop
		d := (a[i] ^ b[i]) & swapMask
		a[i] ^= d
		b[i] ^= d
	}
}

//ct:strict
//go:noinline
func (c fqCfg) rqComb160(dst, src *[jumpDivBase]int16, fg0 [2]int64) {
	f0, g0 := fg0[0], fg0[1]
	q, m, q12, q12i16 := c.q, c.m, c.q12, c.q12i16
	for i := range 160 { // ct:public-loop
		v := f0*int64(dst[i]) - g0*int64(src[i])
		qhat := (v*m + (1 << 39)) >> 40
		dst[i] = int16((v-qhat*q+q12)&0x7FFF) - q12i16
	}
}

//ct:strict
//go:noinline
func (c fqCfg) rqComb161(dst, src *[jumpDivBase + 1]int16, fg0 [2]int64) {
	f0, g0 := fg0[0], fg0[1]
	q, m, q12, q12i16 := c.q, c.m, c.q12, c.q12i16
	for i := range 161 { // ct:public-loop
		v := f0*int64(dst[i]) - g0*int64(src[i])
		qhat := (v*m + (1 << 39)) >> 40
		dst[i] = int16((v-qhat*q+q12)&0x7FFF) - q12i16
	}
}

//ct:strict
//go:noinline
func rqShiftUp161(s *[jumpDivBase + 1]int16) {
	for k := range 160 { // ct:public-loop
		s[160-k] = s[159-k]
	}
	s[0] = 0
}

//ct:strict
//go:noinline
func rqShiftDown160(s *[jumpDivBase]int16) {
	for i := range 159 { // ct:public-loop
		s[i] = s[i+1]
	}
	s[159] = 0
}

//ct:strict
//go:noinline
func rqBaseStep(c fqCfg, st *rqBaseState, delta int32) int32 {
	packed := kernels.DivStepInner(delta, st.g[0])
	swap := uint16((packed >> 31) & 1)
	delta = int32(subtleext.ToI16(uint16(packed & 0xFFFF)))
	swapMask := subtleext.ToI16(subtleext.SelectMaskU16(swap))
	rqSwap160(&st.f, &st.g, swapMask)
	rqSwap161(&st.u, &st.q, swapMask)
	rqSwap161(&st.v, &st.r, swapMask)
	fg0 := [2]int64{int64(st.f[0]), int64(st.g[0])}
	c.rqComb160(&st.g, &st.f, fg0)
	rqShiftDown160(&st.g)
	c.rqComb161(&st.q, &st.u, fg0)
	c.rqComb161(&st.r, &st.v, fg0)
	rqShiftUp161(&st.u)
	rqShiftUp161(&st.v)
	return delta
}

// rqDivStepsBase executes t <= jumpDivBase constant-time divsteps on in.f, in.g of length t
// and writes the resulting 2x2 polynomial transition matrix into m (each entry length t+1).
func rqDivStepsBase(in rqJumpIn, m rqMat2) int32 {
	t := int(in.t)
	delta := in.delta
	if t <= 0 || t > jumpDivBase || len(in.f) < t || len(in.g) < t {
		return delta
	}
	var st rqBaseState
	copy(st.f[:t], in.f)
	copy(st.g[:t], in.g)
	st.u[0] = 1
	st.r[0] = 1

	for range t {
		delta = rqBaseStep(in.c, &st, delta)
	}
	subtleext.ClearI16(m.u)
	subtleext.ClearI16(m.v)
	subtleext.ClearI16(m.q)
	subtleext.ClearI16(m.r)
	copy(m.u, st.u[:t+1])
	copy(m.v, st.v[:t+1])
	copy(m.q, st.q[:t+1])
	copy(m.r, st.r[:t+1])
	subtleext.ClearI16(st.f[:])
	subtleext.ClearI16(st.g[:])
	subtleext.ClearI16(st.u[:])
	subtleext.ClearI16(st.v[:])
	subtleext.ClearI16(st.q[:])
	subtleext.ClearI16(st.r[:])
	return delta
}

func takeNTT4Bufs(ntt *nttCtx, n int) (b [4][]uint64, ok bool) {
	okAll := true
	for i := range 4 {
		var okI bool
		b[i], _, okI = takeU64(ntt.buf[i], n)
		okAll = okAll && okI
	}
	return b, okAll
}

func (c fqCfg) applyMatShiftNTT(ntt *nttCtx, m rqMat2, inOut [2][2][]int16) {
	inFG, outFG := inOut[0], inOut[1]
	t := len(inFG[0])
	k := len(outFG[0])
	j := t - k
	if j <= 0 || k <= 0 || t > nttMaxN {
		return
	}
	n, logN := nextPow2(t)
	b, ok := takeNTT4Bufs(ntt, n)
	if !ok {
		return
	}
	fBuf, gBuf, aBuf, bBuf := b[0], b[1], b[2], b[3]

	loadPolyNTT(fBuf, inFG[0])
	ntt.fwd(fBuf)
	loadPolyNTT(gBuf, inFG[1])
	ntt.fwd(gBuf)

	loadPolyNTT(aBuf, m.u)
	ntt.fwd(aBuf)
	nttPointMul(aBuf, aBuf, fBuf)
	loadPolyNTT(bBuf, m.v)
	ntt.fwd(bBuf)
	nttPointMulAcc(aBuf, bBuf, gBuf)
	ntt.invUnscaled(aBuf)
	if _, shifted, ok := takeU64(aBuf, j); ok {
		c.storePolyNTTScaled(outFG[0], shifted, logN)
	}

	loadPolyNTT(aBuf, m.q)
	ntt.fwd(aBuf)
	nttPointMul(aBuf, aBuf, fBuf)
	loadPolyNTT(bBuf, m.r)
	ntt.fwd(bBuf)
	nttPointMulAcc(aBuf, bBuf, gBuf)
	ntt.invUnscaled(aBuf)
	if _, shifted, ok := takeU64(aBuf, j); ok {
		c.storePolyNTTScaled(outFG[1], shifted, logN)
	}
}

func takeNTTMatBufs(ntt *nttCtx, n int) (b [7][]uint64, ok bool) {
	okAll := true
	for i := range 7 {
		var okI bool
		b[i], _, okI = takeU64(ntt.buf[i], n)
		okAll = okAll && okI
	}
	return b, okAll
}

func (c fqCfg) mulMat2NTT(ntt *nttCtx, out, m2, m1 rqMat2) {
	outLen := len(out.u)
	if outLen <= 0 || outLen > nttMaxN {
		return
	}
	n, logN := nextPow2(outLen)
	b, ok := takeNTTMatBufs(ntt, n)
	if !ok {
		return
	}
	u1, v1, q1, r1, a, bb, tmp := b[0], b[1], b[2], b[3], b[4], b[5], b[6]

	loadPolyNTT(u1, m1.u)
	ntt.fwd(u1)
	loadPolyNTT(v1, m1.v)
	ntt.fwd(v1)
	loadPolyNTT(q1, m1.q)
	ntt.fwd(q1)
	loadPolyNTT(r1, m1.r)
	ntt.fwd(r1)

	loadPolyNTT(a, m2.u)
	ntt.fwd(a)
	loadPolyNTT(bb, m2.v)
	ntt.fwd(bb)
	nttPointMul(tmp, a, u1)
	nttPointMulAcc(tmp, bb, q1)
	ntt.invUnscaled(tmp)
	c.storePolyNTTScaled(out.u, tmp, logN)

	nttPointMul(a, a, v1)
	nttPointMulAcc(a, bb, r1)
	ntt.invUnscaled(a)
	c.storePolyNTTScaled(out.v, a, logN)

	loadPolyNTT(a, m2.q)
	ntt.fwd(a)
	loadPolyNTT(bb, m2.r)
	ntt.fwd(bb)
	nttPointMul(u1, a, u1)
	nttPointMulAcc(u1, bb, q1)
	ntt.invUnscaled(u1)
	c.storePolyNTTScaled(out.q, u1, logN)

	nttPointMul(v1, a, v1)
	nttPointMulAcc(v1, bb, r1)
	ntt.invUnscaled(v1)
	c.storePolyNTTScaled(out.r, v1, logN)
}

type rqJumpIn struct {
	c     fqCfg
	ntt   *nttCtx
	t     int32
	delta int32
	f     []int16
	g     []int16
}

func splitJumpScratch(scratch []int16, j, k int) (m1, m2 rqMat2, fMid, gMid, rem []int16, ok bool) {
	var ok1, ok2, ok3, ok4 bool
	m1, rem, ok1 = splitRQMat2(scratch, j+1)
	m2, rem, ok2 = splitRQMat2(rem, k+1)
	fMid, rem, ok3 = takeI16(rem, k)
	gMid, rem, ok4 = takeI16(rem, k)
	return m1, m2, fMid, gMid, rem, ok1 && ok2 && ok3 && ok4
}

// rqJumpDivSteps implements Bernstein-Yang constant-time JumpDivSteps over GF(q)[x]
// using caller-supplied scratch (0 heap allocations) and verified kernels.DivStepInner.
func rqJumpDivSteps(in rqJumpIn, out rqMat2, scratch []int16) int32 {
	t := int(in.t)
	if t <= jumpDivBase {
		return rqDivStepsBase(in, out)
	}
	j := t >> 1
	k := t - j

	m1, m2, fMid, gMid, rem, okS := splitJumpScratch(scratch, j, k)
	fLo, _, okF := takeI16(in.f, j)
	gLo, _, okG := takeI16(in.g, j)
	if !okS || !okF || !okG {
		return in.delta
	}

	delta := rqJumpDivSteps(rqJumpIn{c: in.c, ntt: in.ntt, t: int32(j & 0x7FFFFFFF), delta: in.delta, f: fLo, g: gLo}, m1, rem)
	in.c.applyMatShiftNTT(in.ntt, m1, [2][2][]int16{{in.f, in.g}, {fMid, gMid}})
	delta = rqJumpDivSteps(rqJumpIn{c: in.c, ntt: in.ntt, t: int32(k & 0x7FFFFFFF), delta: delta, f: fMid, g: gMid}, m2, rem)
	in.c.mulMat2NTT(in.ntt, out, m2, m1)
	return delta
}

func evalJumpFinalF0(p Parameters, mOut rqMat2, fg [2][]int16, t int) int16 {
	var f0Final int32
	for i, fv := range fg[0] {
		if ui := t - i; ui >= 0 && ui < len(mOut.u) {
			f0Final = int32(fqFreeze(p, f0Final+int32(mOut.u[ui])*int32(fv)))
		}
	}
	for i, gv := range fg[1] {
		if vi := t - i; vi >= 0 && vi < len(mOut.v) {
			f0Final = int32(fqFreeze(p, f0Final+int32(mOut.v[vi])*int32(gv)))
		}
	}
	return subtleext.ToI16(uint16(f0Final & 0xFFFF))
}

func initRQJumpPolys(p Parameters, fBuf, gBuf *[2 * maxP]int16, in *[maxP]int8) bool {
	n := p.p
	if n <= 1 || n > maxP {
		return false
	}
	fSl := fBuf[:n+1]
	gSl := gBuf[:n]
	fSl[0] = 1
	fSl[n-1] = -1
	fSl[n] = -1
	for i := range n {
		if idx := n - 1 - i; idx >= 0 && idx < len(gSl) {
			gSl[idx] = fqFreeze(p, 3*int32(in[i]))
		}
	}
	return true
}

func clearNTTBufs(ntt *nttCtx) {
	for i := range ntt.buf {
		subtleext.ClearU64(ntt.buf[i])
	}
}

// rqRecip3Jump computes out = (3*in)^(-1) in R/q via constant-time Bernstein-Yang JumpDivSteps.
func rqRecip3Jump(p Parameters, out *[maxP]int16, in *[maxP]int8) bool {
	n := p.p
	var fBuf, gBuf [2 * maxP]int16
	if n <= 1 || n > maxP || !initRQJumpPolys(p, &fBuf, &gBuf, in) {
		return false
	}
	t := 2*n - 1
	var outPool [4 * (2 * maxP)]int16
	var scratch [14 * (2 * maxP)]int16
	var fwdTw, invTw [nttMaxN]uint64
	var b0, b1, b2, b3, b4, b5, b6 [nttMaxN]uint64
	ntt := nttCtx{
		fwdTw: fwdTw[:],
		invTw: invTw[:],
		buf:   [7][]uint64{b0[:], b1[:], b2[:], b3[:], b4[:], b5[:], b6[:]},
	}
	mOut, _, okM := splitRQMat2(outPool[:], t+1)
	if !okM {
		subtleext.ClearI16(fBuf[:])
		subtleext.ClearI16(gBuf[:])
		return false
	}
	maxN, _ := nextPow2(t + 1)
	initNTTCtx(&ntt, maxN)
	delta := rqJumpDivSteps(rqJumpIn{
		c: makeFqCfg(p), ntt: &ntt, t: int32(t & 0x7FFFFFFF), delta: 1,
		f: fBuf[:t], g: gBuf[:t],
	}, mOut, scratch[:])
	f0Final := evalJumpFinalF0(p, mOut, [2][]int16{fBuf[:n+1], gBuf[:n]}, t)
	scale := int32(fqRecip(p, f0Final))
	for i := range n {
		if idx := n - i; idx >= 0 && idx < len(mOut.v) {
			out[i] = fqFreeze(p, scale*int32(mOut.v[idx]))
		}
	}
	ok := sntrupRecipCheck(delta)
	subtleext.ClearI16(fBuf[:])
	subtleext.ClearI16(gBuf[:])
	subtleext.ClearI16(outPool[:])
	subtleext.ClearI16(scratch[:])
	clearNTTBufs(&ntt)
	return ok
}
