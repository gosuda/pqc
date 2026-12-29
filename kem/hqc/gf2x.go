package hqc

import (
	"encoding/binary"

	"gosuda.org/pqc/internal/keccak"
	"gosuda.org/pqc/internal/kernels"
	"gosuda.org/pqc/internal/subtleext"
)

// clmul64 computes the 128-bit carryless product a * b over GF(2)[x] in constant time
// with zero lookup tables and zero branches.
//
//ct:strict
//go:noinline
func clmul64(a, b uint64) (hi, lo uint64) {
	mask0 := uint64(0) - (b & 1)
	lo = a & mask0
	for k := 1; k < 64; k++ { // ct:public-loop
		m := uint64(0) - ((b >> uint8(k)) & 1)
		lo ^= (a << uint8(k)) & m
		hi ^= (a >> uint8(64-k)) & m
	}
	return hi, lo
}

func schoolbookMul(dst, a, b []uint64) {
	clear(dst)
	for i, ai := range a {
		if i >= len(dst) {
			break
		}
		dstRow := dst[i:]
		for j, bj := range b {
			hi, lo := clmul64(ai, bj)
			if j+1 < len(dstRow) {
				dstRow[j] ^= lo
				dstRow[j+1] ^= hi
			}
		}
	}
}

func xorSliceInto(dst, src []uint64) {
	n := min(len(dst), len(src))
	dst = dst[:n]
	src = src[:n]
	for i := range dst {
		dst[i] ^= src[i]
	}
}

func sumHalves(dst, lo, hi []uint64) {
	n := min(len(lo), len(hi), len(dst))
	for i := range n {
		dst[i] = lo[i] ^ hi[i]
	}
	if len(hi) > len(lo) && len(lo) < len(dst) {
		dst[len(lo)] = hi[len(hi)-1]
	}
}

func takeU64(s []uint64, n int) (head, tail []uint64, ok bool) {
	if n < 0 || len(s) < n {
		return nil, nil, false
	}
	return s[:n], s[n:], true
}

func splitKaratsubaScratch(scratch []uint64, high int) (aSum, bSum, z1, sub []uint64, ok bool) {
	var rem []uint64
	aSum, rem, ok = takeU64(scratch, high)
	if !ok {
		return nil, nil, nil, nil, false
	}
	bSum, rem, ok = takeU64(rem, high)
	if !ok {
		return nil, nil, nil, nil, false
	}
	z1, sub, ok = takeU64(rem, 2*high)
	return aSum, bSum, z1, sub, ok
}

func karatsubaSplitMul(dst, a, b, scratch []uint64) {
	n := len(a)
	if len(b) < n || len(dst) < 2*n {
		return
	}
	half := n >> 1
	high := n - half
	aSum, bSum, z1, subScratch, ok := splitKaratsubaScratch(scratch, high)
	if !ok {
		return
	}
	dstLo, dstHi, ok := takeU64(dst, 2*half)
	if !ok {
		return
	}
	karatsubaMul(dstLo, a[:half], b[:half], subScratch)
	karatsubaMul(dstHi, a[half:], b[half:], subScratch)

	sumHalves(aSum, a[:half], a[half:])
	sumHalves(bSum, b[:half], b[half:])
	karatsubaMul(z1, aSum, bSum, subScratch)

	xorSliceInto(z1, dstLo)
	xorSliceInto(z1, dstHi)
	if _, dstMid, okMid := takeU64(dst, half); okMid {
		xorSliceInto(dstMid, z1)
	}
}

// karatsubaMul computes dst[0..2*n-1] = a[0..n-1] * b[0..n-1] in GF(2)[x] using
// recursive Karatsuba over uint64 words with caller-supplied scratch (zero allocs).
func karatsubaMul(dst, a, b, scratch []uint64) {
	n := len(a)
	sp, okStep := planHQCKaratsubaStepCore(n, len(b), len(dst), len(scratch))
	if !okStep || n <= 0 || n > maxVecWords || len(b) < n || len(dst) < 2*n {
		return
	}
	a, b, dst = a[:n], b[:n], dst[:2*n]
	if sp.UseBase {
		schoolbookMul(dst, a, b)
		return
	}
	karatsubaSplitMul(dst, a, b, scratch)
}

func shiftedProdWord(prod []uint64, idx int, bitShift uint8) uint64 {
	if idx < 0 || idx >= len(prod) {
		return 0
	}
	hi := prod[idx] >> bitShift
	if bitShift != 0 && idx+1 < len(prod) {
		hi |= prod[idx+1] << (64 - bitShift)
	}
	return hi
}

func foldGF2XModN(p Parameters, dst *[maxVecWords]uint64, prod *[2 * maxVecWords]uint64) {
	nw := p.vecWords
	nw2 := 2 * nw
	if nw <= 0 || nw > maxVecWords || nw2 <= 0 || nw2 > len(prod) || p.n <= 0 || p.n > maxN {
		return
	}
	wordShift := p.n >> 6
	bitShift := uint8(p.n & 63)
	ps := prod[:nw2]
	for i := range nw {
		dst[i] = prod[i] ^ shiftedProdWord(ps, i+wordShift, bitShift)
	}
	dst[nw-1] &= p.lastMask
}

// gf2xMulMod computes dst = a * b mod (x^n - 1) in constant time over dense bit-vectors.
func gf2xMulMod(p Parameters, dst, a, b *[maxVecWords]uint64) {
	nw := p.vecWords
	if nw <= 0 || nw > maxVecWords || p.n <= 0 || p.n > maxN {
		return
	}
	var prod [2 * maxVecWords]uint64
	var scratch [6 * maxVecWords]uint64
	karatsubaMul(prod[:2*nw], a[:nw], b[:nw], scratch[:])
	foldGF2XModN(p, dst, &prod)
	subtleext.ClearU64(prod[:])
	subtleext.ClearU64(scratch[:])
}

func gf2xAdd(p Parameters, dst, a, b *[maxVecWords]uint64) {
	nw := p.vecWords
	if nw <= 0 || nw > maxVecWords {
		return
	}
	for i := range nw {
		dst[i] = a[i] ^ b[i]
	}
	dst[nw-1] &= p.lastMask
}

func vecToBytes(p Parameters, dst []byte, src *[maxVecWords]uint64) {
	vl, ok := validateHQCVecLayoutCore(p.id, len(dst))
	vb := int(vl.VecBytes)
	if !ok || vb <= 0 || vb > maxVecBytes || len(dst) < vb {
		return
	}
	fullWords := int(vl.FullWords)
	out := dst[:vb]
	for i := range fullWords {
		if len(out) >= 8 && i < maxVecWords {
			binary.LittleEndian.PutUint64(out[:8], src[i])
			out = out[8:]
		}
	}
	writeTailBytes(out, src, fullWords, int(vl.RemBytes))
}

func writeTailBytes(out []byte, src *[maxVecWords]uint64, wordIdx, rem int) {
	if rem <= 0 || wordIdx < 0 || wordIdx >= maxVecWords || len(out) < rem {
		return
	}
	v := src[wordIdx]
	for b := range rem {
		out[b] = byte((v >> uint8((8*b)&63)) & 0xFF)
	}
}

func readFullVecWords(dst *[maxVecWords]uint64, in []byte, fullWords int) []byte {
	for i := range fullWords {
		if len(in) >= 8 && i < maxVecWords {
			dst[i] = binary.LittleEndian.Uint64(in[:8])
			in = in[8:]
		}
	}
	return in
}

func bytesToVec(p Parameters, dst *[maxVecWords]uint64, src []byte) {
	vl, ok := validateHQCVecLayoutCore(p.id, len(src))
	nw, vb := int(vl.VecWords), int(vl.VecBytes)
	if !ok || nw <= 0 || nw > maxVecWords || vb <= 0 || vb > maxVecBytes || len(src) < vb {
		return
	}
	clear(dst[:nw])
	fullWords := int(vl.FullWords)
	in := readFullVecWords(dst, src[:vb], fullWords)
	readTailBytes(dst, in, fullWords, int(vl.RemBytes))
	dst[nw-1] &= p.lastMask
}

func readTailBytes(dst *[maxVecWords]uint64, in []byte, wordIdx, rem int) {
	if rem <= 0 || wordIdx < 0 || wordIdx >= maxVecWords || len(in) < rem {
		return
	}
	var v uint64
	for b := range rem {
		v |= uint64(in[b]) << uint8((8*b)&63)
	}
	dst[wordIdx] = v
}

func hqcBarrettN(p Parameters, x uint32) uint16 {
	switch p.id {
	case paramID1:
		return kernels.HQCBarrettReduce17669(x)
	case paramID3:
		return kernels.HQCBarrettReduce35851(x)
	default:
		return kernels.HQCBarrettReduce57637(x)
	}
}

func sampleUniformIndex24(p Parameters, xof *keccak.Sponge) uint32 {
	var buf3 [3]byte
	defer subtleext.ClearBytes(buf3[:])
	for {
		xof.Read(buf3[:])
		u24 := uint32(buf3[0]) | (uint32(buf3[1]) << 8) | (uint32(buf3[2]) << 16)
		if subtleext.DeclassifyBool(u24 < p.barrettTh, "hqc-keygen-uniform-rejection") { // pqc:declassify=hqc_uniform_rejection_independent
			return uint32(hqcBarrettN(p, u24))
		}
	}
}

func isDupInPrefix(support *[maxW]uint32, count int, cand uint32) uint32 {
	var found uint32
	for j := range count {
		if j < len(support) {
			found = kernels.HQCCTDupCheckStep(cand, support[j], found)
		}
	}
	return found
}

// sampleFixedWeightKeyGen implements HQC v5.1 SampleFixedWeightVect$ (KeyGen ONLY)
// using unbiased 24-bit rejection modulo n via verified HQCBarrettReduceN and HQCCTDupCheckStep.
// Never called during encapsulation or decapsulation.
func sampleFixedWeightKeyGen(p Parameters, dst *[maxVecWords]uint64, xof *keccak.Sponge, wt int) {
	n, ok := validateHQCSupportWeightCore(p.id, wt)
	if !ok || wt <= 0 || wt > maxW || n <= wt {
		return
	}
	var support [maxW]uint32
	for i := range wt {
		for {
			cand := sampleUniformIndex24(p, xof)
			if subtleext.DeclassifyBool(isDupInPrefix(&support, i, cand) == 0, "hqc-keygen-dup-rejection") { // pqc:declassify=hqc_dup_rejection_independent
				support[i] = cand
				break
			}
		}
	}
	supportToDense(p, dst, support[:wt])
	clear(support[:])
}

//ct:strict
//go:noinline
func resolveSupportCT(support *[maxW]uint32, wt uint32) {
	for step := range 150 { // ct:public-loop
		i := uint32((149 - step) & 0xFFFF)
		var found uint32
		cand := support[149-step]
		for j := range 150 { // ct:public-loop
			ju := uint32(j & 0xFFFF)
			gtI := (i - ju) >> 31
			ltWt := (ju - wt) >> 31
			inRange := uint32(0) - (gtI & ltWt)
			stepFound := kernels.HQCCTDupCheckStep(cand, support[j], found)
			found = (stepFound & inRange) | (found & ^inRange)
		}
		mask := subtleext.SelectMaskU32(found)
		support[149-step] = (i & mask) | (cand & ^mask)
	}
}

// sampleFixedWeightCT implements rejection-free constant-time Sendrier Fisher-Yates
// (HQC v5.1 SampleFixedWeightVect) for Encaps and Decaps with zero secret-dependent
// rejection loops or XOF squeezes.
func sampleFixedWeightCT(p Parameters, dst *[maxVecWords]uint64, xof *keccak.Sponge, wt int) {
	n, ok := validateHQCSupportWeightCore(p.id, wt)
	if !ok || wt <= 0 || wt > maxW || n <= wt {
		return
	}
	var raw [maxW * 4]byte
	rawSlice := raw[:4*wt]
	xof.Read(rawSlice)

	var support [maxW]uint32
	rem := rawSlice
	for i := range wt {
		if len(rem) < 4 {
			break
		}
		u32 := binary.LittleEndian.Uint32(rem[:4])
		rem = rem[4:]
		span := uint64((p.n - i) & 0xFFFF)
		support[i] = uint32(i&0xFFFF) + uint32(((uint64(u32)*span)>>32)&0xFFFF)
	}
	resolveSupportCT(&support, uint32(wt&0xFFFF))
	supportToDense(p, dst, support[:wt])
	subtleext.ClearBytes(rawSlice)
	clear(support[:])
}

func supportToDense(p Parameters, dst *[maxVecWords]uint64, support []uint32) {
	nw := p.vecWords
	if nw <= 0 || nw > maxVecWords {
		return
	}
	clear(dst[:nw])
	for _, pos := range support {
		targetWord := pos >> 6
		bitVal := uint64(1) << uint8(pos&63)
		for wd := range nw {
			eq := 1 ^ subtleext.IsNonZeroU32(uint32(wd&0xFFFF)^targetWord)
			mask := uint64(0) - uint64(eq)
			dst[wd] |= bitVal & mask
		}
	}
	dst[nw-1] &= p.lastMask
}

// sampleUniformVec samples a dense uniform random vector in {0,1}^n from xof.
func sampleUniformVec(p Parameters, dst *[maxVecWords]uint64, xof *keccak.Sponge) {
	vb := p.vecBytes
	if vb <= 0 || vb > maxVecBytes {
		return
	}
	var raw [maxVecBytes]byte
	xof.Read(raw[:vb])
	bytesToVec(p, dst, raw[:vb])
	subtleext.ClearBytes(raw[:vb])
}
