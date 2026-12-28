package hqc

import (
	"slices"

	"gosuda.org/pqc/conservative/internal/kernels"
	"gosuda.org/pqc/conservative/internal/subtleext"
)

// hqcGFAlpha is the HQC v5.1 primitive element alpha = 0x03 of GF(2^8) mod 0x11b.
const hqcGFAlpha uint8 = 0x03

// gfInv computes a^(-1) = a^254 in GF(2^8) mod 0x11b in constant time (0 maps to 0).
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
	if !validateHQCGF256ExpCore(exp) {
		return 0
	}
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

// rsGenPoly builds the HQC v5.1 RS generator polynomial g(X) = prod_{j=1}^{2*delta} (X + alpha^j)
// over GF(2^8) mod 0x11b with alpha = 0x03.
func rsGenPoly(delta int, g *[2*maxDelta + 1]uint8) {
	if delta <= 0 || delta > maxDelta {
		return
	}
	clear(g[:])
	g[0] = 1
	aj := uint8(1)
	t2 := 2 * delta
	for j := 1; j <= t2; j++ {
		aj = kernels.HQCGFMul(aj, hqcGFAlpha)
		for i := j; i >= 1; i-- {
			g[i] = g[i-1] ^ kernels.HQCGFMul(g[i], aj)
		}
		g[0] = kernels.HQCGFMul(g[0], aj)
	}
}

func rsPolyRemainder(rem []uint8, g *[2*maxDelta + 1]uint8, msg []byte) {
	if len(rem) == 0 || len(rem) > 2*maxDelta {
		return
	}
	lastIdx := len(rem) - 1
	for _, mb := range slices.Backward(msg) {
		fb := mb ^ rem[lastIdx]
		for j := lastIdx; j >= 1; j-- {
			rem[j] = rem[j-1] ^ kernels.HQCGFMul(fb, g[j])
		}
		rem[0] = kernels.HQCGFMul(fb, g[0])
	}
}

func rsEncode(p Parameters, out *[maxN1]uint8, msg []byte) {
	rs, ok := validateHQCRSBoundsCore(p.id, len(msg))
	t2, k, n1 := int(rs.TwoDelta), int(rs.K), int(rs.N1)
	if !ok || t2 <= 0 || t2 > 2*maxDelta || k <= 0 || k > len(msg) || n1 <= t2 || n1 > maxN1 {
		return
	}
	var g [2*maxDelta + 1]uint8
	rsGenPoly(int(rs.Delta), &g)

	var remArr [2 * maxDelta]uint8
	rem := remArr[:t2]
	rsPolyRemainder(rem, &g, msg[:k])
	copy(out[:t2], rem)
	copy(out[t2:n1], msg[:k])
	subtleext.ClearBytes(remArr[:])
}

func computeSyndromes(p Parameters, synd *[2 * maxDelta]uint8, r *[maxN1]uint8) {
	rs, ok := validateHQCRSBoundsCore(p.id, p.k)
	t2, n1 := int(rs.TwoDelta), int(rs.N1)
	if !ok || t2 <= 0 || t2 > 2*maxDelta || n1 <= 0 || n1 > maxN1 {
		return
	}
	aj := uint8(1)
	for j := range t2 {
		aj = kernels.HQCGFMul(aj, hqcGFAlpha)
		var acc uint8
		for i := n1 - 1; i >= 0; i-- {
			acc = kernels.HQCGFMul(acc, aj) ^ r[i]
		}
		synd[j] = acc
	}
}

func bmStepSigma(sig, xSigRho []uint8, limit int, coef uint8) {
	if limit < 1 || limit >= len(sig) || limit >= len(xSigRho) {
		return
	}
	sig = sig[:limit+1]
	xSigRho = xSigRho[:limit+1]
	if len(xSigRho) < len(sig) {
		return
	}
	for i := range sig {
		if i == 0 {
			continue
		}
		sig[i] ^= kernels.HQCGFMul(coef, xSigRho[i])
	}
}

func bmNextDiscrepancy(sig, synd []uint8, delta, nextMu int) uint8 {
	if nextMu < 0 || nextMu >= len(synd) {
		return 0
	}
	d := synd[nextMu]
	n := min(min(nextMu, delta)+1, len(sig))
	if n <= 1 {
		return d
	}
	sig = sig[:n]
	for i := 1; i < len(sig); i++ {
		if idx := uint(nextMu - i); idx < uint(len(synd)) {
			d ^= kernels.HQCGFMul(sig[i], synd[idx])
		}
	}
	return d
}

// berlekampMasseyCT implements HQC v5.1 RS.Decode.ComputeErrorLocatorPolynomial in constant time
// (matching v5.1.1 reed_solomon.c bit-for-bit including uncorrectable words).
func berlekampMasseyCT(delta int, sigma *[maxDelta + 1]uint8, synd *[2 * maxDelta]uint8) {
	if delta <= 0 || delta > maxDelta {
		return
	}
	clear(sigma[:])
	var sigmaMu [maxDelta + 1]uint8
	var xSigmaRho [maxDelta + 1]uint8
	sig := sigma[:delta+1]
	sigMu := sigmaMu[:delta+1]
	xRho := xSigmaRho[:delta+1]

	sig[0] = 1
	xRho[1] = 1
	degSigma := uint16(0)
	degSigmaRho := uint16(0)
	rho := uint16(0xFFFF)
	dRho := uint8(1)
	dMu := synd[0]
	t2 := 2 * delta

	for mu := range t2 {
		mu16 := uint16(mu & 0xFFFF)
		dNZ := uint16(1 ^ subtleext.IsZeroU8(dMu))
		dNZMask := uint16(0) - dNZ

		copy(sigMu, sig)
		degSigmaMu := degSigma

		coef := kernels.HQCGFMul(dMu, gfInv(dRho))
		bmStepSigma(sig, xRho, min(mu+1, delta), coef)

		degXSigmaRho := (mu16 - rho) + degSigmaRho
		growBit := (degSigmaMu - degXSigmaRho) >> 15
		growMask := uint16(0) - growBit

		promote16 := dNZMask & growMask
		promote8 := uint8(promote16 & 0xFF)

		degSigma ^= promote16 & (degXSigmaRho ^ degSigma)
		for i := delta; i >= 1; i-- {
			xRho[i] = (promote8 & sigMu[i-1]) ^ (^promote8 & xRho[i-1])
		}
		degSigmaRho ^= promote16 & (degSigmaMu ^ degSigmaRho)
		rho ^= promote16 & (mu16 ^ rho)
		dRho ^= promote8 & (dMu ^ dRho)

		if mu+1 < t2 {
			dMu = bmNextDiscrepancy(sig, synd[:], delta, mu+1)
		}
	}
	subtleext.ClearBytes(sigmaMu[:])
	subtleext.ClearBytes(xSigmaRho[:])
}

func computeZPoly(delta int, z, sigma *[maxDelta + 1]uint8, synd *[2 * maxDelta]uint8) {
	if delta <= 0 || delta > maxDelta {
		return
	}
	clear(z[:])
	z[0] = 1
	for i := range delta {
		acc := synd[i] ^ sigma[i+1]
		for j := range i {
			if idx := i - 1 - j; idx >= 0 && idx < len(synd) {
				acc ^= kernels.HQCGFMul(sigma[j+1], synd[idx])
			}
		}
		z[i+1] = acc
	}
}

func extractSigmaOdd(delta int, sigOdd, sigma *[maxDelta + 1]uint8) {
	if delta <= 0 || delta > maxDelta {
		return
	}
	clear(sigOdd[:])
	for i := range delta + 1 {
		if i&1 != 0 {
			sigOdd[i] = sigma[i]
		}
	}
}

func evalPolyAtPoint(poly []uint8, point uint8) uint8 {
	if len(poly) == 0 {
		return 0
	}
	out := poly[0]
	xp := point
	for j := 1; j < len(poly); j++ {
		out ^= kernels.HQCGFMul(poly[j], xp)
		xp = kernels.HQCGFMul(xp, point)
	}
	return out
}

type rsForneyPolys struct {
	sig []uint8
	z   []uint8
	odd []uint8
}

func rsApplyCorrections(msgOut []byte, r *[maxN1]uint8, msgStart int, polys rsForneyPolys) {
	for i := range msgOut {
		pos := msgStart + i
		betaInv := gfInv(gfPow(hqcGFAlpha, pos))
		ev := evalPolyAtPoint(polys.sig, betaInv)
		num := evalPolyAtPoint(polys.z, betaInv)
		den := evalPolyAtPoint(polys.odd, betaInv)
		isRoot := subtleext.IsZeroU8(ev)
		denNZ := 1 ^ subtleext.IsZeroU8(den)
		validMask := subtleext.SelectMaskU8(isRoot & denNZ)
		mag := kernels.HQCGFMul(num, gfInv(den))
		if pos >= 0 && pos < len(r) {
			msgOut[i] = r[pos] ^ (mag & validMask)
		}
	}
}

// rsDecode performs constant-time HQC v5.1 Reed-Solomon decoding over GF(2^8) mod 0x11b
// (syndromes, Berlekamp-Massey, message-only Chien search, and Z/sigma_odd Forney evaluation).
func rsDecode(p Parameters, msgOut []byte, r *[maxN1]uint8) {
	rs, ok := validateHQCRSBoundsCore(p.id, len(msgOut))
	delta, n1, k := int(rs.Delta), int(rs.N1), int(rs.K)
	if !ok || delta <= 0 || delta > maxDelta || n1 <= 2*delta || n1 > maxN1 || k <= 0 || k > len(msgOut) {
		return
	}
	var synd [2 * maxDelta]uint8
	computeSyndromes(p, &synd, r)

	var sigma [maxDelta + 1]uint8
	berlekampMasseyCT(delta, &sigma, &synd)

	var zPoly [maxDelta + 1]uint8
	var sigOdd [maxDelta + 1]uint8
	computeZPoly(delta, &zPoly, &sigma, &synd)
	extractSigmaOdd(delta, &sigOdd, &sigma)

	rsApplyCorrections(msgOut[:k], r, int(rs.MsgStart), rsForneyPolys{
		sig: sigma[:delta+1],
		z:   zPoly[:delta+1],
		odd: sigOdd[:delta+1],
	})

	subtleext.ClearBytes(synd[:])
	subtleext.ClearBytes(sigma[:])
	subtleext.ClearBytes(zPoly[:])
	subtleext.ClearBytes(sigOdd[:])
}

// rmEncodeByte encodes 1 byte into an HQC v5.1 RM(1,7) codeword [2]uint64 in constant time.
//
//ct:strict
//go:noinline
func rmEncodeByte(b uint8) (lo, hi uint64) {
	m0 := uint32(0) - uint32(b&1)
	m1 := uint32(0) - uint32((b>>1)&1)
	m2 := uint32(0) - uint32((b>>2)&1)
	m3 := uint32(0) - uint32((b>>3)&1)
	m4 := uint32(0) - uint32((b>>4)&1)
	m5 := uint32(0) - uint32((b>>5)&1)
	m6 := uint32(0) - uint32((b>>6)&1)
	m7 := uint32(0) - uint32((b>>7)&1)

	w0 := m7 ^
		(m0 & 0x55555555) ^
		(m1 & 0x33333333) ^
		(m2 & 0x0F0F0F0F) ^
		(m3 & 0xFF00FF00) ^
		(m4 & 0xFFFF0000)
	w1 := w0 ^ m5
	w3 := w1 ^ m6
	w2 := w3 ^ m5
	return uint64(w0) | (uint64(w1) << 32), uint64(w2) | (uint64(w3) << 32)
}

func rmExpandAndSumWord(dst []int16, u32 uint32) {
	if len(dst) < 32 {
		return
	}
	dst = dst[:32]
	for bit := range uint8(32) {
		dst[bit] += int16((u32 >> (bit ^ 7)) & 1)
	}
}

func rmAccumulateWords(w *[128]int16, words []uint64, mult int) {
	cur := words
	for range mult {
		if len(cur) < 2 {
			break
		}
		lo, hi := cur[0], cur[1]
		cur = cur[2:]
		rmExpandAndSumWord(w[0:32], uint32(lo&0xFFFFFFFF))
		rmExpandAndSumWord(w[32:64], uint32((lo>>32)&0xFFFFFFFF))
		rmExpandAndSumWord(w[64:96], uint32(hi&0xFFFFFFFF))
		rmExpandAndSumWord(w[96:128], uint32((hi>>32)&0xFFFFFFFF))
	}
}

//ct:strict
//go:noinline
func rmHadamardTransform(dst, src *[128]int16) {
	for i := range 64 { // ct:public-loop
		packed := kernels.HQCRMHadamardStep(src[2*i], src[2*i+1])
		dst[i] = subtleext.ToI16(uint16((packed >> 16) & 0xFFFF))
		dst[i+64] = subtleext.ToI16(uint16(packed & 0xFFFF))
	}
	for range 3 { // ct:public-loop
		for i := range 64 { // ct:public-loop
			packed := kernels.HQCRMHadamardStep(dst[2*i], dst[2*i+1])
			src[i] = subtleext.ToI16(uint16((packed >> 16) & 0xFFFF))
			src[i+64] = subtleext.ToI16(uint16(packed & 0xFFFF))
		}
		for i := range 64 { // ct:public-loop
			packed := kernels.HQCRMHadamardStep(src[2*i], src[2*i+1])
			dst[i] = subtleext.ToI16(uint16((packed >> 16) & 0xFFFF))
			dst[i+64] = subtleext.ToI16(uint16(packed & 0xFFFF))
		}
	}
}

//ct:strict
//go:noinline
func rmFindPeakByte(w *[128]int16) uint8 {
	peakAbs := int32(0)
	peakVal := int32(0)
	peakPos := int32(0)
	for idx := range 128 { // ct:public-loop
		t := int32(w[idx])
		posMask := (-t) >> 31
		absVal := (posMask & t) | (^posMask & -t)
		updMask := (peakAbs - absVal) >> 31
		peakVal ^= updMask & (peakVal ^ t)
		peakPos ^= updMask & (peakPos ^ int32(idx))
		peakAbs ^= updMask & (peakAbs ^ absVal)
	}
	msb := ((-peakVal) >> 31) & 1
	return uint8((peakPos | (msb << 7)) & 0xFF)
}

// rmDecodeByte decodes mult*128 bits (2*mult uint64 words) into 1 byte using the
// HQC v5.1 constant-time 7-stage Fast Hadamard Transform via verified HQCRMHadamardStep.
func rmDecodeByte(words []uint64, mult int) uint8 {
	if mult <= 0 || mult > 8 || len(words) < 2*mult {
		return 0
	}
	var expanded [128]int16
	var transform [128]int16
	rmAccumulateWords(&expanded, words[:2*mult], mult)
	rmHadamardTransform(&transform, &expanded)
	transform[0] -= int16((64 * mult) & 0x7FFF)
	res := rmFindPeakByte(&transform)
	clear(expanded[:])
	clear(transform[:])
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

func rmrsEncodeLoop(rem []uint64, rsCW *[maxN1]uint8, n1, mult int) {
	if n1 <= 0 || n1 > maxN1 || mult <= 0 || mult > 8 {
		return
	}
	wordsPerSym := 2 * mult
	for i := range n1 {
		lo, hi := rmEncodeByte(rsCW[i])
		if len(rem) < wordsPerSym {
			break
		}
		fillRMCodeword(rem[:wordsPerSym], lo, hi, mult)
		rem = rem[wordsPerSym:]
	}
}

// rmrsEncode encodes a k-byte message into an n1*n2-bit codeword stored in dst.
func rmrsEncode(p Parameters, dst *[maxVecWords]uint64, msg []byte) {
	rm, ok := validateHQCRMBoundsCore(p.id)
	nw, n1, mult := int(rm.VecWords), int(rm.N1), int(rm.Mult)
	if !ok || nw <= 0 || nw > maxVecWords || n1 <= 0 || n1 > maxN1 || mult <= 0 || mult > 8 {
		return
	}
	clear(dst[:nw])
	var rsCW [maxN1]uint8
	rsEncode(p, &rsCW, msg)
	rmrsEncodeLoop(dst[:nw], &rsCW, n1, mult)
	subtleext.ClearBytes(rsCW[:])
}

func rmrsDecodeLoop(rsRec *[maxN1]uint8, rem []uint64, n1, mult int) {
	if n1 <= 0 || n1 > maxN1 || mult <= 0 || mult > 8 {
		return
	}
	wordsPerSym := 2 * mult
	for i := range n1 {
		if len(rem) < wordsPerSym {
			break
		}
		rsRec[i] = rmDecodeByte(rem[:wordsPerSym], mult)
		rem = rem[wordsPerSym:]
	}
}

// rmrsDecode decodes an n1*n2-bit received vector back into a k-byte message in constant time.
func rmrsDecode(p Parameters, msgOut []byte, src *[maxVecWords]uint64) {
	rm, ok := validateHQCRMBoundsCore(p.id)
	nw, n1, mult := int(rm.VecWords), int(rm.N1), int(rm.Mult)
	if !ok || nw <= 0 || nw > maxVecWords || n1 <= 0 || n1 > maxN1 || mult <= 0 || mult > 8 {
		return
	}
	var rsRec [maxN1]uint8
	rmrsDecodeLoop(&rsRec, src[:nw], n1, mult)
	rsDecode(p, msgOut, &rsRec)
	subtleext.ClearBytes(rsRec[:])
}
