package fndsa

import (
	"crypto/sha3"
	"encoding/binary"
)

const (
	qMod = 12289
)

func modQ(x int32) uint16 {
	r := x % qMod
	if r < 0 {
		r += qMod
	}
	return uint16(r) //nolint:gosec // r is in [0, 12288]
}

func modAdd(a, b uint16) uint16 {
	s := uint32(a) + uint32(b)
	if s >= qMod {
		s -= qMod
	}
	return uint16(s) //nolint:gosec // bounded by qMod
}

func modSub(a, b uint16) uint16 {
	s := int32(a) - int32(b)
	if s < 0 {
		s += qMod
	}
	return uint16(s) //nolint:gosec // bounded by qMod
}

func modMul(a, b uint16) uint16 {
	return uint16((uint32(a) * uint32(b)) % qMod)
}

func modPow(a uint16, e uint32) uint16 {
	res := uint16(1)
	base := a
	for e > 0 {
		if e&1 == 1 {
			res = modMul(res, base)
		}
		base = modMul(base, base)
		e >>= 1
	}
	return res
}

func modInv(a uint16) (uint16, bool) {
	if a == 0 {
		return 0, false
	}
	return modPow(a, qMod-2), true
}

func bitRev(x int, logn uint8) int {
	r := 0
	for range logn {
		r = (r << 1) | (x & 1)
		x >>= 1
	}
	return r
}

func psiForN(n int) (psi, invPsi, invN uint16) {
	if n == 512 {
		return 49, 1254, 12265
	}
	return 7, 8778, 12277
}

// nttForward computes the negacyclic NTT of a (length n) mod qMod = 12289 in-place.
func nttForward(a []uint16, logn uint8) {
	n := 1 << logn
	psi, _, _ := psiForN(n)
	pows := make([]uint16, n)
	pows[0] = 1
	for i := 1; i < n; i++ {
		pows[i] = modMul(pows[i-1], psi)
	}
	t := n
	for m := 1; m < n; m <<= 1 {
		t >>= 1
		for i := range m {
			j1 := 2 * i * t
			j2 := j1 + t
			s := pows[bitRev(m+i, logn)]
			for j := j1; j < j2; j++ {
				u := a[j]
				v := modMul(a[j+t], s)
				a[j] = modAdd(u, v)
				a[j+t] = modSub(u, v)
			}
		}
	}
}

// nttInverse computes the inverse negacyclic NTT of a (length n) mod qMod = 12289 in-place.
func nttInverse(a []uint16, logn uint8) {
	n := 1 << logn
	_, invPsi, invN := psiForN(n)
	invPows := make([]uint16, n)
	invPows[0] = 1
	for i := 1; i < n; i++ {
		invPows[i] = modMul(invPows[i-1], invPsi)
	}
	t := 1
	for m := n; m > 1; m >>= 1 {
		h := m >> 1
		j1 := 0
		for i := range h {
			j2 := j1 + t
			s := invPows[bitRev(h+i, logn)]
			for j := j1; j < j2; j++ {
				u := a[j]
				v := a[j+t]
				a[j] = modAdd(u, v)
				a[j+t] = modMul(modSub(u, v), s)
			}
			j1 += 2 * t
		}
		t <<= 1
	}
	for i := range a {
		a[i] = modMul(a[i], invN)
	}
}

// computePublicH computes h = g * f^{-1} mod (qMod, x^n + 1).
func computePublicH(f, g []int8, logn uint8) ([]uint16, bool) {
	n := 1 << logn
	fNTT := make([]uint16, n)
	gNTT := make([]uint16, n)
	for i := range n {
		fNTT[i] = modQ(int32(f[i]))
		gNTT[i] = modQ(int32(g[i]))
	}
	nttForward(fNTT, logn)
	nttForward(gNTT, logn)
	hNTT := make([]uint16, n)
	for i := range n {
		invF, ok := modInv(fNTT[i])
		if !ok {
			return nil, false
		}
		hNTT[i] = modMul(gNTT[i], invF)
	}
	nttInverse(hNTT, logn)
	return hNTT, true
}

func polyMulModQ(a, b []uint16, logn uint8) []uint16 {
	n := 1 << logn
	aNTT := append([]uint16(nil), a...)
	bNTT := append([]uint16(nil), b...)
	nttForward(aNTT, logn)
	nttForward(bNTT, logn)
	for i := range n {
		aNTT[i] = modMul(aNTT[i], bNTT[i])
	}
	nttInverse(aNTT, logn)
	return aNTT
}

// packPublicKey encodes 1B header (0x00 | logn) || 14-bit big-endian packed h (897B / 1793B).
func packPublicKey(h []uint16, logn uint8) []byte {
	n := 1 << logn
	out := make([]byte, 1+(n*14)/8)
	out[0] = logn
	acc := uint32(0)
	accBits := 0
	pos := 1
	for i := range n {
		acc = (acc << 14) | uint32(h[i])
		accBits += 14
		for accBits >= 8 {
			accBits -= 8
			out[pos] = byte((acc >> accBits) & 0xFF)
			pos++
		}
	}
	return out
}

// unpackPublicKey strictly parses 1B header || 14-bit packed h checking every coeff < qMod.
func unpackPublicKey(encoded []byte, logn uint8) ([]uint16, bool) {
	n := 1 << logn
	if len(encoded) != 1+(n*14)/8 || encoded[0] != logn {
		return nil, false
	}
	h := make([]uint16, n)
	acc := uint32(0)
	accBits := 0
	pos := 1
	for i := range n {
		for accBits < 14 {
			acc = (acc << 8) | uint32(encoded[pos])
			pos++
			accBits += 8
		}
		accBits -= 14
		val := uint16((acc >> accBits) & 0x3FFF)
		if val >= qMod {
			return nil, false
		}
		h[i] = val
	}
	return h, true
}

// hashToPoint maps (nonce, pkDigest, ctx, msg) to n coefficients in [0, qMod-1] via SHAKE256.
func (pk *PublicKey) hashToPoint(nonce []byte, ctxStr string, msg []byte) []uint16 {
	logn := pk.params.logn
	n := 1 << logn
	xof := sha3.NewSHAKE256()
	_, _ = xof.Write([]byte(domHashPoint))
	_, _ = xof.Write([]byte{logn, byte(len(ctxStr))}) //nolint:gosec // bounded <= 255
	_, _ = xof.Write([]byte(ctxStr))
	_, _ = xof.Write(pk.pkDigest[:])
	_, _ = xof.Write(nonce)
	_, _ = xof.Write(msg)

	c := make([]uint16, n)
	var buf [2]byte
	for i := 0; i < n; {
		_, _ = xof.Read(buf[:])
		v := binary.BigEndian.Uint16(buf[:])
		if v < 61445 { // 5 * 12289
			c[i] = v % qMod
			i++
		}
	}
	return c
}

type bitWriter struct {
	buf     []byte
	bitPos  int
	maxBits int
}

func (bw *bitWriter) writeBit(b byte) bool {
	if bw.bitPos >= bw.maxBits {
		return false
	}
	if b != 0 {
		bw.buf[bw.bitPos>>3] |= 1 << (7 - (bw.bitPos & 7))
	}
	bw.bitPos++
	return true
}

func (bw *bitWriter) writeCoeff(v int16) bool {
	if v < -2047 || v > 2047 {
		return false
	}
	sign := byte(0)
	mag := int(v)
	if mag < 0 {
		sign = 1
		mag = -mag
	}
	if !bw.writeBit(sign) {
		return false
	}
	for b := 6; b >= 0; b-- {
		if !bw.writeBit(byte((mag >> b) & 1)) {
			return false
		}
	}
	for range mag >> 7 {
		if !bw.writeBit(0) {
			return false
		}
	}
	return bw.writeBit(1)
}

// compEncode applies exact Falcon Golomb-Rice compression (k=7) of s2 into dstLen bytes.
func compEncode(s2 []int16, dstLen int) ([]byte, bool) {
	bw := bitWriter{buf: make([]byte, dstLen), maxBits: dstLen * 8}
	for _, v := range s2 {
		if !bw.writeCoeff(v) {
			return nil, false
		}
	}
	return bw.buf, true
}

type bitReader struct {
	src     []byte
	bitPos  int
	maxBits int
}

func (br *bitReader) readBit() (byte, bool) {
	if br.bitPos >= br.maxBits {
		return 0, false
	}
	b := (br.src[br.bitPos>>3] >> (7 - (br.bitPos & 7))) & 1
	br.bitPos++
	return b, true
}

func (br *bitReader) readUnary() (int, bool) {
	hi := 0
	for {
		b, ok := br.readBit()
		if !ok {
			return 0, false
		}
		if b == 1 {
			return hi, true
		}
		hi++
		if hi > 16 {
			return 0, false
		}
	}
}

func (br *bitReader) readCoeff() (int16, bool) {
	sign, ok := br.readBit()
	if !ok {
		return 0, false
	}
	low := 0
	for range 7 {
		b, ok := br.readBit()
		if !ok {
			return 0, false
		}
		low = (low << 1) | int(b)
	}
	hi, ok := br.readUnary()
	if !ok {
		return 0, false
	}
	mag := (hi << 7) | low
	if (sign == 1 && mag == 0) || mag > 2047 {
		return 0, false
	}
	if sign == 1 {
		return int16(-mag), true //nolint:gosec // |mag| <= 2047
	}
	return int16(mag), true //nolint:gosec // |mag| <= 2047
}

// compDecode strictly decompresses Falcon Golomb-Rice bytes into n int16 coefficients,
// rejecting non-canonical -0, overflow, or non-zero trailing padding bits.
func compDecode(src []byte, n int) ([]int16, bool) {
	br := bitReader{src: src, maxBits: len(src) * 8}
	s2 := make([]int16, n)
	for i := range n {
		v, ok := br.readCoeff()
		if !ok {
			return nil, false
		}
		s2[i] = v
	}
	for br.bitPos < br.maxBits {
		b, _ := br.readBit()
		if b != 0 {
			return nil, false
		}
	}
	return s2, true
}
