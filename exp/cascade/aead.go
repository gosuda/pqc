package cascade

import (
	"crypto/aes"
	"crypto/cipher"
	"crypto/sha3"
	"crypto/subtle"
	"encoding/binary"
	"math"

	"gosuda.org/pqc"
)

const (
	aegisNonceSize = 32
	aegisTagSize   = 32
	gcmNonceSize   = 12
	gcmOrigTagSize = 16
	gcmCTXTagSize  = 32
	gcmTotalTag    = gcmOrigTagSize + gcmCTXTagSize

	domCascadeCTX = "gosuda.org/pqc/cascadepqs/aesgcm-ctx/v1"
)

func aeadNonceSize(id pqc.AEADID) (int, error) {
	switch id {
	case pqc.AEADAEGIS256CMT:
		return aegisNonceSize, nil
	case pqc.AEADAES256GCMCTX:
		return gcmNonceSize, nil
	default:
		return 0, pqc.ErrUnsupportedSuite
	}
}

func aeadTagSize(id pqc.AEADID) (int, error) {
	switch id {
	case pqc.AEADAEGIS256CMT:
		return aegisTagSize, nil
	case pqc.AEADAES256GCMCTX:
		return gcmTotalTag, nil
	default:
		return 0, pqc.ErrUnsupportedSuite
	}
}

func aeadSeal(id pqc.AEADID, key *[32]byte, nonce, dst, pt, aad []byte) ([]byte, error) {
	switch id {
	case pqc.AEADAEGIS256CMT:
		if len(nonce) != aegisNonceSize {
			return nil, pqc.ErrInvalidInput
		}
		var n [aegisNonceSize]byte
		copy(n[:], nonce)
		out := aegisSealCMT(dst, key, &n, pt, aad)
		pqc.ClearBytes(n[:])
		return out, nil
	case pqc.AEADAES256GCMCTX:
		if len(nonce) != gcmNonceSize {
			return nil, pqc.ErrInvalidInput
		}
		const maxAESGCM uint64 = (1 << 36) - 32
		if uint64(len(pt)) > maxAESGCM {
			return nil, pqc.ErrMessageTooLarge
		}
		blk, err := aes.NewCipher(key[:])
		if err != nil {
			return nil, pqc.ErrInvalidKey
		}
		g, err := cipher.NewGCM(blk)
		if err != nil {
			return nil, pqc.ErrInvalidKey
		}
		out := g.Seal(dst, nonce, pt, aad)
		origTag := out[len(out)-gcmOrigTagSize:]
		ctxTag := computeCTXTag(key, nonce, aad, origTag)
		out = append(out, ctxTag[:]...)
		pqc.ClearBytes(ctxTag[:])
		return out, nil
	default:
		return nil, pqc.ErrUnsupportedSuite
	}
}

func aeadOpen(id pqc.AEADID, key *[32]byte, nonce, dst, ct, aad []byte) ([]byte, error) {
	switch id {
	case pqc.AEADAEGIS256CMT:
		if len(nonce) != aegisNonceSize || len(ct) < aegisTagSize {
			return nil, pqc.ErrOpenFailed
		}
		var n [aegisNonceSize]byte
		copy(n[:], nonce)
		pt, err := aegisOpenCMT(dst, key, &n, ct, aad)
		pqc.ClearBytes(n[:])
		return pt, err
	case pqc.AEADAES256GCMCTX:
		if len(nonce) != gcmNonceSize || len(ct) < gcmTotalTag {
			return nil, pqc.ErrOpenFailed
		}
		ctAndOrig := ct[:len(ct)-gcmCTXTagSize]
		origTag := ctAndOrig[len(ctAndOrig)-gcmOrigTagSize:]
		wantCTX := ct[len(ct)-gcmCTXTagSize:]
		gotCTX := computeCTXTag(key, nonce, aad, origTag)
		ok := subtle.ConstantTimeCompare(gotCTX[:], wantCTX)
		pqc.ClearBytes(gotCTX[:])
		if ok != 1 {
			return nil, pqc.ErrOpenFailed
		}
		blk, err := aes.NewCipher(key[:])
		if err != nil {
			return nil, pqc.ErrOpenFailed
		}
		g, err := cipher.NewGCM(blk)
		if err != nil {
			return nil, pqc.ErrOpenFailed
		}
		pt, err := g.Open(dst, nonce, ctAndOrig, aad)
		if err != nil {
			return nil, pqc.ErrOpenFailed
		}
		return pt, nil
	default:
		return nil, pqc.ErrUnsupportedSuite
	}
}

func computeCTXTag(key *[32]byte, nonce, aad, origTag []byte) [gcmCTXTagSize]byte {
	var lenBuf [8]byte
	binary.BigEndian.PutUint64(lenBuf[:], uint64(len(aad)))
	h := sha3.New256()
	_, _ = h.Write([]byte(domCascadeCTX))
	_, _ = h.Write(key[:])
	_, _ = h.Write(nonce)
	_, _ = h.Write(lenBuf[:])
	_, _ = h.Write(aad)
	_, _ = h.Write(origTag)
	var out [gcmCTXTagSize]byte
	h.Sum(out[:0])
	return out
}

// Self-contained pure-Go RFC 10032 AEGIS-256-CMT (zero root/internal imports).

var (
	aegisC0 = [16]byte{
		0x00, 0x01, 0x01, 0x02, 0x03, 0x05, 0x08, 0x0d,
		0x15, 0x22, 0x37, 0x59, 0x90, 0xe9, 0x79, 0x62,
	}
	aegisC1 = [16]byte{
		0xdb, 0x3d, 0x18, 0x55, 0x6d, 0xc2, 0x2f, 0xf1,
		0x20, 0x11, 0x31, 0x42, 0x73, 0xb5, 0x28, 0xdd,
	}
	aegisCMTPrefix = [28]byte{
		'g', 'o', 's', 'u', 'd', 'a', '.', 'p', 'q', 'c', '.',
		'a', 'e', 'g', 'i', 's', '2', '5', '6', 'c', 'm', 't',
		'.', 'a', 'd', '.', 'v', '1',
	}
)

type aegisState [6][16]byte

func (s *aegisState) clear() {
	for i := range 6 {
		pqc.ClearBytes(s[i][:])
	}
}

func xor16(a, b [16]byte) [16]byte {
	var out [16]byte
	for i := range 16 {
		out[i] = a[i] ^ b[i]
	}
	return out
}

func and16(a, b [16]byte) [16]byte {
	var out [16]byte
	for i := range 16 {
		out[i] = a[i] & b[i]
	}
	return out
}

func xtime(b uint8) uint8 {
	hi := uint8(0) - (b >> 7)
	return (b << 1) ^ (0x1B & hi)
}

func aesSBoxBitsliced(in [16]byte) [16]byte {
	var p [8]uint16
	for i := range 16 {
		v := uint16(in[i])
		p[7] |= ((v >> 0) & 1) << i
		p[6] |= ((v >> 1) & 1) << i
		p[5] |= ((v >> 2) & 1) << i
		p[4] |= ((v >> 3) & 1) << i
		p[3] |= ((v >> 4) & 1) << i
		p[2] |= ((v >> 5) & 1) << i
		p[1] |= ((v >> 6) & 1) << i
		p[0] |= ((v >> 7) & 1) << i
	}
	x0, x1, x2, x3, x4, x5, x6, x7 := p[0], p[1], p[2], p[3], p[4], p[5], p[6], p[7]
	y14 := x3 ^ x5
	y13 := x0 ^ x6
	y9 := x0 ^ x3
	y8 := x0 ^ x5
	t0 := x1 ^ x2
	y1 := t0 ^ x7
	y4 := y1 ^ x3
	y12 := y13 ^ y14
	y2 := y1 ^ x0
	y5 := y1 ^ x6
	y3 := y5 ^ y8
	t1 := x4 ^ y12
	y15 := t1 ^ x5
	y20 := t1 ^ x1
	y6 := y15 ^ x7
	y10 := y15 ^ t0
	y11 := y20 ^ y9
	y7 := x7 ^ y11
	y17 := y10 ^ y11
	y19 := y10 ^ y8
	y16 := t0 ^ y11
	y21 := y13 ^ y16
	y18 := x0 ^ y16

	t2 := y12 & y15
	t4 := (y3 & y6) ^ t2
	t6 := (y4 & x7) ^ t2
	t7 := y13 & y16
	t9 := (y5 & y1) ^ t7
	t11 := (y2 & y7) ^ t7
	t12 := y9 & y11
	t14 := (y14 & y17) ^ t12
	t16 := (y8 & y10) ^ t12
	t21 := (t4 ^ t14) ^ y20
	t22 := (t6 ^ t16) ^ y19
	t23 := (t9 ^ t14) ^ y21
	t24 := (t11 ^ t16) ^ y18
	t25 := t21 ^ t22
	t26 := t21 & t23
	t27 := t24 ^ t26
	t29 := (t25 & t27) ^ t22
	t33 := ((t22 ^ t26) & (t23 ^ t24)) ^ t24
	t36 := t24 & (t27 ^ t33)
	t37 := t36 ^ (t23 ^ t33)
	t40 := t25 ^ (t29 & (t27 ^ t36))
	t41 := t40 ^ t37
	t42 := t29 ^ t33
	t43 := t29 ^ t40
	t44 := t33 ^ t37
	t45 := t42 ^ t41

	z0 := t44 & y15
	z1 := t37 & y6
	z2 := t33 & x7
	z3 := t43 & y16
	z4 := t40 & y1
	z5 := t29 & y7
	z6 := t42 & y11
	z7 := t45 & y17
	z8 := t41 & y10
	z9 := t44 & y12
	z10 := t37 & y3
	z11 := t33 & y4
	z12 := t43 & y13
	z13 := t40 & y5
	z14 := t29 & y2
	z15 := t42 & y9
	z16 := t45 & y14
	z17 := t41 & y8

	t46 := z15 ^ z16
	t47 := z10 ^ z11
	t48 := z5 ^ z13
	t49 := z9 ^ z10
	t50 := z2 ^ z12
	t51 := z2 ^ z5
	t52 := z7 ^ z8
	t53 := z0 ^ z3
	t54 := z6 ^ z7
	t55 := z16 ^ z17
	t56 := z12 ^ t48
	t57 := t50 ^ t53
	t58 := z4 ^ t46
	t59 := z3 ^ t54
	t60 := t46 ^ t57
	t61 := z14 ^ t57
	t62 := t52 ^ t58
	t63 := t49 ^ t58
	t64 := z4 ^ t59
	t65 := t61 ^ t62
	t66 := z1 ^ t63

	s0 := t59 ^ t63
	s6 := ^(t56 ^ t62)
	s7 := ^(t48 ^ t60)
	t67 := t64 ^ t65
	s3 := t53 ^ t66
	s4 := t51 ^ t66
	s5 := t47 ^ t65
	s1 := ^(t64 ^ s3)
	s2 := ^(t55 ^ t67)
	sp := [8]uint16{s0, s1, s2, s3, s4, s5, s6, s7}

	var out [16]byte
	for i := range 16 {
		var v uint8
		v |= uint8((sp[7]>>i)&1) << 0
		v |= uint8((sp[6]>>i)&1) << 1
		v |= uint8((sp[5]>>i)&1) << 2
		v |= uint8((sp[4]>>i)&1) << 3
		v |= uint8((sp[3]>>i)&1) << 4
		v |= uint8((sp[2]>>i)&1) << 5
		v |= uint8((sp[1]>>i)&1) << 6
		v |= uint8((sp[0]>>i)&1) << 7
		out[i] = v
	}
	return out
}

func aesRound(st, rk [16]byte) [16]byte {
	s := aesSBoxBitsliced(st)
	var sr [16]byte
	sr[0], sr[1], sr[2], sr[3] = s[0], s[5], s[10], s[15]
	sr[4], sr[5], sr[6], sr[7] = s[4], s[9], s[14], s[3]
	sr[8], sr[9], sr[10], sr[11] = s[8], s[13], s[2], s[7]
	sr[12], sr[13], sr[14], sr[15] = s[12], s[1], s[6], s[11]

	var out [16]byte
	for c := range 4 {
		i := c * 4
		a0, a1, a2, a3 := sr[i], sr[i+1], sr[i+2], sr[i+3]
		t := a0 ^ a1 ^ a2 ^ a3
		out[i] = a0 ^ t ^ xtime(a0^a1) ^ rk[i]
		out[i+1] = a1 ^ t ^ xtime(a1^a2) ^ rk[i+1]
		out[i+2] = a2 ^ t ^ xtime(a2^a3) ^ rk[i+2]
		out[i+3] = a3 ^ t ^ xtime(a3^a0) ^ rk[i+3]
	}
	return out
}

func (s *aegisState) update(m [16]byte) {
	tmp := aesRound(s[5], xor16(s[0], m))
	s[5] = aesRound(s[4], s[5])
	s[4] = aesRound(s[3], s[4])
	s[3] = aesRound(s[2], s[3])
	s[2] = aesRound(s[1], s[2])
	s[1] = aesRound(s[0], s[1])
	s[0] = tmp
}

func (s *aegisState) init(key, nonce *[32]byte) {
	var k0, k1, n0, n1 [16]byte
	copy(k0[:], key[:16])
	copy(k1[:], key[16:])
	copy(n0[:], nonce[:16])
	copy(n1[:], nonce[16:])
	k0n0 := xor16(k0, n0)
	k1n1 := xor16(k1, n1)

	s[0] = k0n0
	s[1] = k1n1
	s[2] = aegisC1
	s[3] = aegisC0
	s[4] = xor16(k0, aegisC0)
	s[5] = xor16(k1, aegisC1)
	for range 4 {
		s.update(k0)
		s.update(k1)
		s.update(k0n0)
		s.update(k1n1)
	}
	pqc.ClearBytes(k0[:])
	pqc.ClearBytes(k1[:])
	pqc.ClearBytes(n0[:])
	pqc.ClearBytes(n1[:])
	pqc.ClearBytes(k0n0[:])
	pqc.ClearBytes(k1n1[:])
}

func (s *aegisState) keystream() [16]byte {
	return xor16(xor16(s[1], s[4]), xor16(s[5], and16(s[2], s[3])))
}

func (s *aegisState) absorbAD(ad []byte) {
	var blk [16]byte
	for len(ad) >= 16 {
		copy(blk[:], ad[:16])
		s.update(blk)
		ad = ad[16:]
	}
	if len(ad) > 0 {
		blk = [16]byte{}
		copy(blk[:], ad)
		s.update(blk)
	}
	pqc.ClearBytes(blk[:])
}

func (s *aegisState) finalize256(adBitLen, msgBitLen uint64) [32]byte {
	var lenBlk [16]byte
	binary.LittleEndian.PutUint64(lenBlk[0:8], adBitLen)
	binary.LittleEndian.PutUint64(lenBlk[8:16], msgBitLen)
	t := xor16(s[3], lenBlk)
	for range 7 {
		s.update(t)
	}
	t0 := xor16(xor16(s[0], s[1]), s[2])
	t1 := xor16(xor16(s[3], s[4]), s[5])
	var tag [32]byte
	copy(tag[:16], t0[:])
	copy(tag[16:], t1[:])
	return tag
}

func hashADForAEGISCMT(ad []byte) [64]byte {
	h := sha3.New512()
	_, _ = h.Write(aegisCMTPrefix[:])
	_, _ = h.Write(ad)
	var out [64]byte
	h.Sum(out[:0])
	return out
}

func sliceForAppend(in []byte, n int) (head, tail []byte) {
	base := len(in)
	if n < 0 || base > math.MaxInt-n {
		return nil, nil
	}
	total := base + n
	if cap(in) >= total {
		head = in[:total]
	} else {
		head = make([]byte, total)
		copy(head, in)
	}
	return head, head[base:]
}

func aegisSealCMT(dst []byte, key, nonce *[32]byte, pt, ad []byte) []byte {
	adDigest := hashADForAEGISCMT(ad)
	defer pqc.ClearBytes(adDigest[:])
	ret, out := sliceForAppend(dst, len(pt)+aegisTagSize)
	ptOut := out[:len(pt)]
	tagOut := out[len(pt):]

	var s aegisState
	s.init(key, nonce)
	s.absorbAD(adDigest[:])

	var xi [16]byte
	remPT := pt
	remDst := ptOut
	for len(remPT) >= 16 {
		copy(xi[:], remPT[:16])
		ci := xor16(xi, s.keystream())
		copy(remDst[:16], ci[:])
		s.update(xi)
		remPT = remPT[16:]
		remDst = remDst[16:]
	}
	if len(remPT) > 0 {
		xi = [16]byte{}
		copy(xi[:], remPT)
		ci := xor16(xi, s.keystream())
		copy(remDst, ci[:len(remPT)])
		s.update(xi)
	}
	pqc.ClearBytes(xi[:])

	tag := s.finalize256(uint64(len(adDigest))*8, uint64(len(pt))*8)
	copy(tagOut, tag[:])
	pqc.ClearBytes(tag[:])
	s.clear()
	return ret
}

func aegisOpenCMT(dst []byte, key, nonce *[32]byte, ctAndTag, ad []byte) ([]byte, error) {
	if len(ctAndTag) < aegisTagSize {
		return nil, pqc.ErrOpenFailed
	}
	adDigest := hashADForAEGISCMT(ad)
	defer pqc.ClearBytes(adDigest[:])
	ctLen := len(ctAndTag) - aegisTagSize
	ct := ctAndTag[:ctLen]
	wantTag := ctAndTag[ctLen:]

	ret, ptOut := sliceForAppend(dst, ctLen)

	var s aegisState
	s.init(key, nonce)
	s.absorbAD(adDigest[:])

	var ci, xi [16]byte
	remCT := ct
	remDst := ptOut
	for len(remCT) >= 16 {
		copy(ci[:], remCT[:16])
		xi = xor16(ci, s.keystream())
		copy(remDst[:16], xi[:])
		s.update(xi)
		remCT = remCT[16:]
		remDst = remDst[16:]
	}
	if rem := len(remCT); rem > 0 {
		ci = [16]byte{}
		copy(ci[:], remCT)
		xi = xor16(ci, s.keystream())
		copy(remDst, xi[:rem])
		for i := rem; i < 16; i++ {
			xi[i] = 0
		}
		s.update(xi)
	}
	pqc.ClearBytes(ci[:])
	pqc.ClearBytes(xi[:])

	gotTag := s.finalize256(uint64(len(adDigest))*8, uint64(ctLen)*8)
	ok := subtle.ConstantTimeCompare(gotTag[:], wantTag)
	pqc.ClearBytes(gotTag[:])
	s.clear()
	if ok != 1 {
		pqc.ClearBytes(ptOut)
		return nil, pqc.ErrOpenFailed
	}
	return ret, nil
}
