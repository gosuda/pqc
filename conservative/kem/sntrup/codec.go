package sntrup

import "gosuda.org/pqc/conservative/internal/subtleext"

const encodeLimit uint32 = 16384

// divModU30 computes (x / m, x % m) for x < 2^30 and m in [1, 16383] without hardware DIV.
func divModU30(x uint32, m uint16) (q, r uint32) {
	m32 := uint32(m)
	for bit := 29; bit >= 0; bit-- {
		r = (r << 1) | ((x >> uint8(bit)) & 1)
		diff := r - m32
		borrow := diff >> 31
		mask := uint32(0) - (1 ^ borrow)
		r = (diff & mask) | (r & ^mask)
		q = (q << 1) | (1 ^ borrow)
	}
	return q, r
}

// div3U16 divides a multiple of 3 in [0, 8191] by 3 without hardware DIV.
func div3U16(v uint16) uint16 {
	return uint16(((uint32(v) * 43691) >> 17) & 0xFFFF)
}

func radixFlushBytes(out []byte, rv, mv uint32) ([]byte, uint32, uint32) {
	for mv >= encodeLimit && len(out) > 0 {
		out[0] = byte(rv & 0xFF)
		out = out[1:]
		rv >>= 8
		mv = (mv + 255) >> 8
	}
	return out, rv, mv
}

func radixEncodeTail(rs, ms, dstR, dstM []uint16) []uint16 {
	if len(rs) == 1 && len(ms) == 1 && len(dstR) > 0 && len(dstM) > 0 {
		dstR[0], dstM[0] = rs[0], ms[0]
		return dstR[1:]
	}
	return dstR
}

func radixEncodePairs(out []byte, rs, ms []uint16, outBuf *[2][(maxP + 1) / 2]uint16) ([]byte, int) {
	dstR, dstM := outBuf[0][:], outBuf[1][:]
	for len(rs) >= 2 && len(ms) >= 2 && len(dstR) > 0 && len(dstM) > 0 {
		mv := uint32(ms[0]) * uint32(ms[1])
		rv := uint32(rs[0]) + uint32(rs[1])*uint32(ms[0])
		rs, ms = rs[2:], ms[2:]
		out, rv, mv = radixFlushBytes(out, rv, mv)
		dstR[0], dstM[0] = uint16(rv&0xFFFF), uint16(mv&0xFFFF)
		dstR, dstM = dstR[1:], dstM[1:]
	}
	dstR = radixEncodeTail(rs, ms, dstR, dstM)
	return out, len(outBuf[0]) - len(dstR)
}

// radixEncode implements libntruprime's recursive radix encoder Encode(R, M).
func radixEncode(dst []byte, r, m []uint16) int {
	n := len(m)
	st, ok := validateSNTRUPRadixStepCore(n, len(r), len(m))
	if !ok || n > maxP || len(r) < n {
		return 0
	}
	if n == 1 {
		return radixEncodeOne(dst, r[0], m[0])
	}
	var next [2][(maxP + 1) / 2]uint16
	remOut, outLen := radixEncodePairs(dst, r[:n], m[:n], &next)
	written := len(dst) - len(remOut)
	if outLen == int(st.NextLen) && outLen >= 0 && outLen <= len(next[0]) {
		written += radixEncode(remOut, next[0][:outLen], next[1][:outLen])
	}
	return written
}

func radixEncodeOne(dst []byte, rv, mv uint16) int {
	out := dst
	for mv > 1 && len(out) > 0 {
		out[0] = byte(rv & 0xFF)
		out = out[1:]
		rv >>= 8
		mv = (mv + 255) >> 8
	}
	return len(dst) - len(out)
}

type radixDecodeScratch struct {
	bottom [(maxP + 1) / 2]uint16
	m2     [(maxP + 1) / 2]uint16
	r2     [(maxP + 1) / 2]uint16
}

// radixDecode implements libntruprime's recursive radix decoder Decode(S, M).
func radixDecode(dst []uint16, src []byte, m []uint16) {
	n := len(m)
	st, ok := validateSNTRUPRadixStepCore(n, len(dst), len(m))
	if !ok || n > maxP || len(dst) < n {
		return
	}
	if n == 1 {
		radixDecodeOne(dst, src, m[0])
		return
	}
	var sc radixDecodeScratch
	remSrc, outLen := radixDecodeBottom(src, m[:n], &sc)
	if outLen == int(st.NextLen) && outLen >= 0 && outLen <= len(sc.r2) {
		radixDecode(sc.r2[:outLen], remSrc, sc.m2[:outLen])
	}
	radixDecodeUnpack(dst[:n], m[:n], &sc)
}

func radixDecodeOne(dst []uint16, src []byte, m0 uint16) {
	if len(dst) < 1 {
		return
	}
	if m0 == 1 {
		dst[0] = 0
		return
	}
	if m0 <= 256 {
		if len(src) >= 1 {
			_, rem := divModU30(uint32(src[0]), m0)
			dst[0] = uint16(rem & 0xFFFF)
		}
		return
	}
	if len(src) >= 2 {
		v := uint32(src[0]) | (uint32(src[1]) << 8)
		_, rem := divModU30(v, m0)
		dst[0] = uint16(rem & 0xFFFF)
	}
}

func decodeBottomPair(in []byte, mv uint32) ([]byte, uint16, uint16) {
	var b uint16
	if mv >= encodeLimit && len(in) > 0 {
		b = uint16(in[0])
		in = in[1:]
		mv = (mv + 255) >> 8
	}
	if mv >= encodeLimit && len(in) > 0 {
		b |= uint16(in[0]) << 8
		in = in[1:]
		mv = (mv + 255) >> 8
	}
	return in, b, uint16(mv & 0xFFFF)
}

func radixDecodeBottom(src []byte, ms []uint16, sc *radixDecodeScratch) ([]byte, int) {
	in := src
	bot, m2 := sc.bottom[:], sc.m2[:]
	for len(ms) >= 2 && len(bot) > 0 && len(m2) > 0 {
		mv := uint32(ms[0]) * uint32(ms[1])
		ms = ms[2:]
		in, bot[0], m2[0] = decodeBottomPair(in, mv)
		bot, m2 = bot[1:], m2[1:]
	}
	if len(ms) == 1 && len(m2) > 0 {
		m2[0] = ms[0]
		m2 = m2[1:]
	}
	return in, len(sc.m2) - len(m2)
}

func combineDecodedPair(r2Val, botVal uint16, mv uint32) uint32 {
	rv := uint32(r2Val)
	if mv < encodeLimit {
		return rv
	}
	if (mv+255)>>8 >= encodeLimit {
		return (rv << 16) | uint32(botVal)
	}
	return (rv << 8) | uint32(botVal&0xFF)
}

func radixDecodeUnpack(ds, ms []uint16, sc *radixDecodeScratch) {
	r2, bot := sc.r2[:], sc.bottom[:]
	for len(ms) >= 2 && len(ds) >= 2 && len(r2) > 0 && len(bot) > 0 {
		m0, m1 := ms[0], ms[1]
		ms = ms[2:]
		rv := combineDecodedPair(r2[0], bot[0], uint32(m0)*uint32(m1))
		r2, bot = r2[1:], bot[1:]
		qVal, rem0 := divModU30(rv, m0)
		_, rem1 := divModU30(qVal, m1)
		ds[0] = uint16(rem0 & 0xFFFF)
		ds[1] = uint16(rem1 & 0xFFFF)
		ds = ds[2:]
	}
	if len(ds) == 1 && len(r2) > 0 {
		ds[0] = r2[0]
	}
}

func rqEncode(p Parameters, dst []byte, f *[maxP]int16) {
	n, _, qu, ok := validateSNTRUPCodecBoundsCore(p.id, len(dst), sntrupCoreCodecRQ)
	if !ok || n <= 0 || n > maxP {
		return
	}
	var r [maxP]uint16
	var m [maxP]uint16
	q12 := int32(p.q12 & 0x7FFF)
	for i := range n {
		r[i] = uint16((int32(f[i]) + q12) & 0xFFFF)
		m[i] = qu
	}
	radixEncode(dst, r[:n], m[:n])
}

// rqDecodeStrict decodes an Rq public key and verifies canonical encoding by exact re-encoding.
func rqDecodeStrict(p Parameters, out *[maxP]int16, src []byte) bool {
	n, rqB, qu, ok := validateSNTRUPCodecBoundsCore(p.id, len(src), sntrupCoreCodecRQ)
	if !ok || len(src) != rqB || n <= 0 || n > maxP || rqB <= 0 || rqB > maxPKBytes {
		return false
	}
	var r [maxP]uint16
	var m [maxP]uint16
	for i := range n {
		m[i] = qu
	}
	radixDecode(r[:n], src, m[:n])
	q12 := int16(p.q12 & 0x7FFF)
	for i := range n {
		out[i] = subtleext.ToI16(r[i]) - q12
	}
	var reenc [maxPKBytes]byte
	radixEncode(reenc[:rqB], r[:n], m[:n])
	return subtleext.EqualBytes(reenc[:rqB], src) == 1
}

func roundedEncode(p Parameters, dst []byte, f *[maxP]int16) {
	n, _, mu, ok := validateSNTRUPCodecBoundsCore(p.id, len(dst), sntrupCoreCodecRounded)
	if !ok || n <= 0 || n > maxP {
		return
	}
	var r [maxP]uint16
	var m [maxP]uint16
	q12 := int32(p.q12 & 0x7FFF)
	for i := range n {
		r[i] = div3U16(uint16((int32(f[i]) + q12) & 0xFFFF))
		m[i] = mu
	}
	radixEncode(dst, r[:n], m[:n])
}

func roundedDecode(p Parameters, out *[maxP]int16, src []byte) {
	n, _, mu, ok := validateSNTRUPCodecBoundsCore(p.id, len(src), sntrupCoreCodecRounded)
	if !ok || n <= 0 || n > maxP {
		return
	}
	var r [maxP]uint16
	var m [maxP]uint16
	for i := range n {
		m[i] = mu
	}
	radixDecode(r[:n], src, m[:n])
	q12 := int16(p.q12 & 0x7FFF)
	for i := range n {
		out[i] = subtleext.ToI16(r[i]*3) - q12
	}
}

func smallEncode(p Parameters, dst []byte, f *[maxP]int8) {
	n, _, _, ok := validateSNTRUPCodecBoundsCore(p.id, len(dst), sntrupCoreCodecSmall)
	if !ok || n > maxP {
		return
	}
	out := dst
	for i := 0; i < n && len(out) > 0; i += 4 {
		var x uint8
		for k := range 4 {
			if idx := i + k; idx >= 0 && idx < n && idx < maxP {
				x |= uint8((int16(f[idx])+1)&3) << uint8(2*k)
			}
		}
		out[0] = x
		out = out[1:]
	}
}

func decodeSmallChunk(out *[maxP]int8, b uint8, base, n int) uint8 {
	var bad uint8
	for k := range 4 {
		v := (b >> uint8(2*k)) & 3
		if idx := base + k; idx >= 0 && idx < n && idx < maxP {
			bad |= subtleext.IsZeroU8(v ^ 3)
			out[idx] = int8(v) - 1
		} else {
			bad |= v
		}
	}
	return bad
}

func smallDecode(p Parameters, out *[maxP]int8, src []byte) bool {
	n, smB, _, ok := validateSNTRUPCodecBoundsCore(p.id, len(src), sntrupCoreCodecSmall)
	if !ok || len(src) != smB || n <= 0 || n > maxP {
		return false
	}
	in := src
	var bad uint8
	for i := 0; i < n && len(in) > 0; i += 4 {
		bad |= decodeSmallChunk(out, in[0], i, n)
		in = in[1:]
	}
	return subtleext.IsZeroU8(bad) == 1
}
