package fndsa

import (
	"crypto/sha3"
	"encoding/binary"

	"gosuda.org/pqc/sign/exp/internal/fndsaint"
)

// packPublicKey encodes 1B header (0x00 | logn) || 14-bit big-endian packed h (897B / 1793B).
func packPublicKey(h []uint16, logn uint8) []byte {
	n := 1 << logn
	out := make([]byte, 1+(n*14)/8)
	if !fndsaPackPK14BitVerified(h, logn, out) {
		return nil
	}
	return out
}

// unpackPublicKey strictly parses 1B header || 14-bit packed h checking every coeff < Q.
func unpackPublicKey(p Parameters, encoded []byte) ([]uint16, bool) {
	if !validateFNDSAPublicKeyHeader(p.coreSpec(), encoded) {
		return nil, false
	}
	h := make([]uint16, p.degree())
	if !fndsaUnpackPK14BitVerified(encoded, p.logn, h) {
		return nil, false
	}
	return h, true
}

// hashToPoint maps (nonce, pkDigest, ctx, msg) to n coefficients in [0, Q-1] via SHAKE256.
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
			c[i] = fndsaint.ReduceU16(v)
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
// This experimental path is intentionally unchanged and non-constant-time.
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
	byteIdx, bitShift, ok := fndsaBitPosInBounds(br.bitPos, br.maxBits)
	if !ok {
		return 0, false
	}
	b := (br.src[byteIdx] >> bitShift) & 1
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
		if hi > fndsaMaxUnaryHi {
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
	return fndsaValidCompCoeff(sign, low, hi)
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
