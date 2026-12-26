package hqc

import (
	"gosuda.org/pqc/conservative/internal/kernels"
	"gosuda.org/pqc/conservative/internal/subtleext"
)

// gfInv computes a^(-1) = a^254 in GF(2^8) mod 0x11d in constant time (0 maps to 0).
//
//ct:strict
//go:noinline
func gfInv(a uint8) uint8 {
	a2 := kernels.HQCGFMul(a, a)
	a4 := kernels.HQCGFMul(a2, a2)
	a8 := kernels.HQCGFMul(a4, a4)
	a16 := kernels.HQCGFMul(a8, a8)
	a32 := kernels.HQCGFMul(a16, a16)
	a64 := kernels.HQCGFMul(a32, a32)
	a128 := kernels.HQCGFMul(a64, a64)
	r := kernels.HQCGFMul(a2, a4)
	r = kernels.HQCGFMul(r, a8)
	r = kernels.HQCGFMul(r, a16)
	r = kernels.HQCGFMul(r, a32)
	r = kernels.HQCGFMul(r, a64)
	return kernels.HQCGFMul(r, a128)
}

// gfPow computes a^exp in GF(2^8) for public exp in 0..255.
func gfPow(a uint8, exp int) uint8 {
	res := uint8(1)
	base := a
	e := exp
	for e > 0 {
		if e&1 != 0 {
			res = kernels.HQCGFMul(res, base)
		}
		base = kernels.HQCGFMul(base, base)
		e >>= 1
	}
	return res
}

// rsGenPoly builds the RS generator polynomial g(x) = prod_{j=1}^{2*delta} (x - alpha^j) over GF(2^8).
func rsGenPoly(delta int, g *[2*maxDelta + 1]uint8) {
	if delta <= 0 || delta > maxDelta {
		return
	}
	clear(g[:])
	g[0] = 1
	aj := uint8(1)
	t2 := 2 * delta
	for j := 1; j <= t2; j++ {
		aj = kernels.HQCGFMul(aj, 2)
		for i := j; i >= 1; i-- {
			g[i] = g[i-1] ^ kernels.HQCGFMul(g[i], aj)
		}
		g[0] = kernels.HQCGFMul(g[0], aj)
	}
}

func rsEncode(p Parameters, out *[maxN1]uint8, msg []byte) {
	t2 := 2 * p.delta
	k, n1 := p.k, p.n1
	if t2 <= 0 || t2 > 2*maxDelta || k <= 0 || k > len(msg) || n1 <= t2 || n1 > maxN1 {
		return
	}
	var g [2*maxDelta + 1]uint8
	rsGenPoly(p.delta, &g)

	var remArr [2 * maxDelta]uint8
	rem := remArr[:t2]
	lastIdx := len(rem) - 1
	for i := k - 1; i >= 0; i-- {
		fb := msg[i] ^ rem[lastIdx]
		for j := lastIdx; j >= 1; j-- {
			rem[j] = rem[j-1] ^ kernels.HQCGFMul(fb, g[j])
		}
		rem[0] = kernels.HQCGFMul(fb, g[0])
	}
	copy(out[:t2], rem)
	copy(out[t2:n1], msg[:k])
	subtleext.ClearBytes(remArr[:])
}

func ctLessEqU32(a, b uint32) uint8 {
	diff := b - a
	return uint8((1 ^ (diff >> 31)) & 1)
}

func computeOmega(delta int, omega *[2 * maxDelta]uint8, synd *[2 * maxDelta]uint8, sigma *[maxDelta + 1]uint8) {
	if delta <= 0 || delta > maxDelta {
		return
	}
	t2 := 2 * delta
	for i := range t2 {
		var acc uint8
		for j := range delta + 1 {
			if idx := i - j; idx >= 0 && idx < len(synd) {
				acc ^= kernels.HQCGFMul(synd[idx], sigma[j])
			}
		}
		omega[i] = acc
	}
}

// rsDecode performs constant-time Reed-Solomon decoding over GF(2^8) (syndromes,
// Berlekamp-Massey, Chien search, and Forney error evaluation).
func rsDecode(p Parameters, msgOut []byte, r *[maxN1]uint8) {
	delta, n1, k := p.delta, p.n1, p.k
	if delta <= 0 || delta > maxDelta {
		return
	}
	t2 := 2 * delta
	if n1 <= t2 || n1 > maxN1 || k <= 0 || k > len(msgOut) {
		return
	}
	var synd [2 * maxDelta]uint8
	computeSyndromes(p, &synd, r)

	var sigma [maxDelta + 1]uint8
	berlekampMasseyCT(delta, &sigma, &synd)

	var omega [2 * maxDelta]uint8
	computeOmega(delta, &omega, &synd, &sigma)

	var corrected [maxN1]uint8
	copy(corrected[:n1], r[:n1])
	chienForneyCT(p, &corrected, &sigma, &omega)

	copy(msgOut[:k], corrected[t2:n1])
	subtleext.ClearBytes(synd[:])
	subtleext.ClearBytes(sigma[:])
	subtleext.ClearBytes(omega[:])
	subtleext.ClearBytes(corrected[:])
}

func computeSyndromes(p Parameters, synd *[2 * maxDelta]uint8, r *[maxN1]uint8) {
	t2, n1 := 2*p.delta, p.n1
	if t2 <= 0 || t2 > 2*maxDelta || n1 <= 0 || n1 > maxN1 {
		return
	}
	aj := uint8(1)
	for j := range t2 {
		aj = kernels.HQCGFMul(aj, 2)
		var acc uint8
		for i := n1 - 1; i >= 0; i-- {
			acc = kernels.HQCGFMul(acc, aj) ^ r[i]
		}
		synd[j] = acc
	}
}

func bmDiscrepancy(sig, synd []uint8, step int, lVal uint32) uint8 {
	if step < 0 || step >= len(synd) {
		return 0
	}
	d := synd[step]
	for i := 1; i < len(sig); i++ {
		if idx := step - i; idx >= 0 && idx < len(synd) {
			m := subtleext.SelectMaskU8(ctLessEqU32(uint32(i&0xFFFF), lVal))
			d ^= kernels.HQCGFMul(sig[i]&m, synd[idx])
		}
	}
	return d
}

func berlekampMasseyCT(delta int, sigma *[maxDelta + 1]uint8, synd *[2 * maxDelta]uint8) {
	if delta <= 0 || delta > maxDelta {
		return
	}
	var bPoly [maxDelta + 1]uint8
	var tPoly [maxDelta + 1]uint8
	sig := sigma[:delta+1]
	bp := bPoly[:delta+1]
	tp := tPoly[:delta+1]
	sig[0] = 1
	bp[0] = 1
	lVal := uint32(0)
	bScalar := uint8(1)
	t2 := 2 * delta

	for step := range t2 {
		for i := len(bp) - 1; i >= 1; i-- {
			bp[i] = bp[i-1]
		}
		bp[0] = 0

		d := bmDiscrepancy(sig, synd[:], step, lVal)
		dNZ := 1 ^ subtleext.IsZeroU8(d)
		upd := dNZ & ctLessEqU32(2*lVal, uint32(step&0xFFFF))
		updMask8 := subtleext.SelectMaskU8(upd)
		updMask32 := subtleext.SelectMaskU32(uint32(upd))

		copy(tp, sig)
		coef := kernels.HQCGFMul(d, gfInv(bScalar))
		for i := range sig {
			sig[i] ^= kernels.HQCGFMul(coef, bp[i])
			bp[i] = (tp[i] & updMask8) | (bp[i] & ^updMask8)
		}
		newL := uint32((step+1)&0xFFFF) - lVal
		lVal = (newL & updMask32) | (lVal & ^updMask32)
		bScalar = (d & updMask8) | (bScalar & ^updMask8)
	}
	subtleext.ClearBytes(bPoly[:])
	subtleext.ClearBytes(tPoly[:])
}

func evalSigmaAndOmega(xiInv uint8, sig, om []uint8) (ev, evOdd, ov uint8) {
	xp := uint8(1)
	for j, s := range sig {
		ev ^= kernels.HQCGFMul(s, xp)
		if j&1 != 0 {
			evOdd ^= kernels.HQCGFMul(s, gfPow(xiInv, j-1))
		}
		xp = kernels.HQCGFMul(xp, xiInv)
	}
	xp = 1
	for _, o := range om {
		ov ^= kernels.HQCGFMul(o, xp)
		xp = kernels.HQCGFMul(xp, xiInv)
	}
	return ev, evOdd, ov
}

func chienForneyCT(p Parameters, corrected *[maxN1]uint8, sigma *[maxDelta + 1]uint8, omega *[2 * maxDelta]uint8) {
	delta, n1 := p.delta, p.n1
	t2 := 2 * delta
	if delta <= 0 || delta > maxDelta || t2 <= 0 || t2 > len(omega) || n1 <= 0 || n1 > maxN1 {
		return
	}
	sig := sigma[:delta+1]
	om := omega[:t2]
	for i := range n1 {
		xiInv := gfInv(gfPow(2, i))
		ev, evOdd, ov := evalSigmaAndOmega(xiInv, sig, om)
		isRoot := subtleext.IsZeroU8(ev) & (1 ^ subtleext.IsZeroU8(evOdd))
		errVal := kernels.HQCGFMul(ov, gfInv(evOdd))
		corrected[i] ^= errVal & subtleext.SelectMaskU8(isRoot)
	}
}

// rmEncodeByte encodes 1 byte into a 128-bit RM(1,7) codeword [2]uint64 in constant time.
//
//ct:strict
//go:noinline
func rmEncodeByte(b uint8) (lo, hi uint64) {
	m0 := uint64(0) - uint64(b&1)
	m1 := uint64(0) - uint64((b>>1)&1)
	m2 := uint64(0) - uint64((b>>2)&1)
	m3 := uint64(0) - uint64((b>>3)&1)
	m4 := uint64(0) - uint64((b>>4)&1)
	m5 := uint64(0) - uint64((b>>5)&1)
	m6 := uint64(0) - uint64((b>>6)&1)
	m7 := uint64(0) - uint64((b>>7)&1)

	base := m0 ^
		(0xAAAAAAAAAAAAAAAA & m1) ^
		(0xCCCCCCCCCCCCCCCC & m2) ^
		(0xF0F0F0F0F0F0F0F0 & m3) ^
		(0xFF00FF00FF00FF00 & m4) ^
		(0xFFFF0000FFFF0000 & m5) ^
		(0xFFFFFFFF00000000 & m6)
	return base, base ^ m7
}

func rmAccumulateWords(w *[128]int16, words []uint64, mult int) {
	cur := words
	for range mult {
		if len(cur) < 2 {
			break
		}
		lo, hi := cur[0], cur[1]
		cur = cur[2:]
		for i := range 64 {
			bitLo := int16((lo >> uint8(i)) & 1)
			w[i] += 2*bitLo - 1
			bitHi := int16((hi >> uint8(i)) & 1)
			w[64+i] += 2*bitHi - 1
		}
	}
}

func rmHadamardPass(w *[128]int16, step int) {
	if step <= 0 {
		return
	}
	for i := 0; i < 128; i += 2 * step {
		for j := range step {
			aIdx := i + j
			bIdx := aIdx + step
			if aIdx >= 0 && aIdx < 128 && bIdx >= 0 && bIdx < 128 {
				packed := kernels.HQCRMHadamardStep(w[aIdx], w[bIdx])
				w[aIdx] = subtleext.ToI16(uint16((packed >> 16) & 0xFFFF))
				w[bIdx] = subtleext.ToI16(uint16(packed & 0xFFFF))
			}
		}
	}
}

//ct:strict
//go:noinline
func rmFindPeakByte(w *[128]int16) uint8 {
	bestIdx := int16(0)
	bestAbs := int16(-1)
	bestVal := int16(0)
	for idx := range 128 { // ct:public-loop
		v := w[idx]
		sign := v >> 15
		av := (v ^ sign) - sign
		diff := int64(int32(bestAbs)-int32(av)) & 0xFFFFFFFF
		gt := uint16((diff >> 31) & 1)
		bestAbs = subtleext.SelectI16(gt, av, bestAbs)
		bestVal = subtleext.SelectI16(gt, v, bestVal)
		bestIdx = subtleext.SelectI16(gt, int16(idx), bestIdx)
	}
	vU16 := uint16(int32(bestVal) & 0xFFFF)
	pos := uint8((1 ^ (vU16 >> 15)) & 1)
	negU32 := uint32(int64(-int32(bestVal)) & 0xFFFFFFFF)
	b0 := pos & uint8((negU32>>31)&1)
	return uint8(((int32(bestIdx) << 1) | int32(b0)) & 0xFF)
}

// rmDecodeByte decodes mult*128 bits (2*mult uint64 words) into 1 byte using a
// constant-time 7-stage Fast Hadamard Transform via verified HQCRMHadamardStep.
func rmDecodeByte(words []uint64, mult int) uint8 {
	if mult <= 0 || mult > 8 || len(words) < 2*mult {
		return 0
	}
	var w [128]int16
	rmAccumulateWords(&w, words[:2*mult], mult)
	for step := 1; step < 128; step <<= 1 {
		rmHadamardPass(&w, step)
	}
	res := rmFindPeakByte(&w)
	clear(w[:])
	return res
}

func fillRMCodeword(seg []uint64, lo, hi uint64, mult int) {
	for range mult {
		if len(seg) < 2 {
			break
		}
		seg[0] = lo
		seg[1] = hi
		seg = seg[2:]
	}
}

// rmrsEncode encodes a k-byte message into an n1*n2-bit codeword stored in dst.
func rmrsEncode(p Parameters, dst *[maxVecWords]uint64, msg []byte) {
	nw, n1, mult := p.vecWords, p.n1, p.rmMult
	if nw <= 0 || nw > maxVecWords || n1 <= 0 || n1 > maxN1 || mult <= 0 || mult > 8 {
		return
	}
	clear(dst[:nw])
	var rsCW [maxN1]uint8
	rsEncode(p, &rsCW, msg)
	wordsPerSym := 2 * mult
	rem := dst[:nw]
	for i := range n1 {
		lo, hi := rmEncodeByte(rsCW[i])
		if len(rem) < wordsPerSym {
			break
		}
		fillRMCodeword(rem[:wordsPerSym], lo, hi, mult)
		rem = rem[wordsPerSym:]
	}
	subtleext.ClearBytes(rsCW[:])
}

// rmrsDecode decodes an n1*n2-bit received vector back into a k-byte message in constant time.
func rmrsDecode(p Parameters, msgOut []byte, src *[maxVecWords]uint64) {
	nw, n1, mult := p.vecWords, p.n1, p.rmMult
	if nw <= 0 || nw > maxVecWords || n1 <= 0 || n1 > maxN1 || mult <= 0 || mult > 8 {
		return
	}
	var rsRec [maxN1]uint8
	wordsPerSym := 2 * mult
	rem := src[:nw]
	for i := range n1 {
		if len(rem) < wordsPerSym {
			break
		}
		rsRec[i] = rmDecodeByte(rem[:wordsPerSym], mult)
		rem = rem[wordsPerSym:]
	}
	rsDecode(p, msgOut, &rsRec)
	subtleext.ClearBytes(rsRec[:])
}
