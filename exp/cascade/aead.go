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

func aeadSizes(id pqc.AEADID) (nonceLen, tagSz int, maxPT uint64, err error) {
	switch id {
	case pqc.AEADAEGIS256CMT:
		return aegisNonceSize, aegisTagSize, math.MaxUint32 - aegisTagSize, nil
	case pqc.AEADAES256GCMCTX:
		return gcmNonceSize, gcmTotalTag, math.MaxUint32 - gcmTotalTag, nil
	default:
		return 0, 0, 0, pqc.ErrUnsupportedSuite
	}
}

type aeadCtx struct {
	id    pqc.AEADID
	key   *[32]byte
	nonce []byte
}

func (c aeadCtx) seal(dst, pt, aad []byte) ([]byte, error) {
	switch c.id {
	case pqc.AEADAEGIS256CMT:
		return c.sealAEGIS(dst, pt, aad)
	case pqc.AEADAES256GCMCTX:
		return c.sealAESGCMCTX(dst, pt, aad)
	default:
		return nil, pqc.ErrUnsupportedSuite
	}
}

func (c aeadCtx) sealAEGIS(dst, pt, aad []byte) ([]byte, error) {
	if len(c.nonce) != aegisNonceSize {
		return nil, pqc.ErrInvalidInput
	}
	var n [aegisNonceSize]byte
	copy(n[:], c.nonce)
	defer pqc.ClearBytes(n[:])
	var s aegisState
	s.init(c.key, &n)
	defer s.clear()
	return s.sealCMT(dst, pt, aad), nil
}

func (c aeadCtx) sealAESGCMCTX(dst, pt, aad []byte) ([]byte, error) {
	if len(c.nonce) != gcmNonceSize {
		return nil, pqc.ErrInvalidInput
	}
	const maxAESGCM uint64 = (1 << 36) - 32
	if uint64(len(pt)) > maxAESGCM {
		return nil, pqc.ErrMessageTooLarge
	}
	blk, err := aes.NewCipher(c.key[:])
	if err != nil {
		return nil, pqc.ErrInvalidKey
	}
	g, err := cipher.NewGCM(blk)
	if err != nil {
		return nil, pqc.ErrInvalidKey
	}
	out := g.Seal(dst, c.nonce, pt, aad)
	origTag := out[len(out)-gcmOrigTagSize:]
	ctxTag := computeCTXTag(c.key, c.nonce, aad, origTag)
	out = append(out, ctxTag[:]...)
	pqc.ClearBytes(ctxTag[:])
	return out, nil
}

func (c aeadCtx) open(dst, ct, aad []byte) ([]byte, error) {
	switch c.id {
	case pqc.AEADAEGIS256CMT:
		return c.openAEGIS(dst, ct, aad)
	case pqc.AEADAES256GCMCTX:
		return c.openAESGCMCTX(dst, ct, aad)
	default:
		return nil, pqc.ErrUnsupportedSuite
	}
}

func (c aeadCtx) openAEGIS(dst, ct, aad []byte) ([]byte, error) {
	if len(c.nonce) != aegisNonceSize || len(ct) < aegisTagSize {
		return nil, pqc.ErrOpenFailed
	}
	var n [aegisNonceSize]byte
	copy(n[:], c.nonce)
	defer pqc.ClearBytes(n[:])
	var s aegisState
	s.init(c.key, &n)
	defer s.clear()
	return s.openCMT(dst, ct, aad)
}

func (c aeadCtx) openAESGCMCTX(dst, ct, aad []byte) ([]byte, error) {
	if len(c.nonce) != gcmNonceSize || len(ct) < gcmTotalTag {
		return nil, pqc.ErrOpenFailed
	}
	ctAndOrig := ct[:len(ct)-gcmCTXTagSize]
	origTag := ctAndOrig[len(ctAndOrig)-gcmOrigTagSize:]
	wantCTX := ct[len(ct)-gcmCTXTagSize:]
	gotCTX := computeCTXTag(c.key, c.nonce, aad, origTag)
	ok := subtle.ConstantTimeCompare(gotCTX[:], wantCTX)
	pqc.ClearBytes(gotCTX[:])
	if ok != 1 {
		return nil, pqc.ErrOpenFailed
	}
	blk, err := aes.NewCipher(c.key[:])
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	g, err := cipher.NewGCM(blk)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	pt, err := g.Open(dst, c.nonce, ctAndOrig, aad)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	return pt, nil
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
	p := aesBitslicePack(in)
	x7, y := aesSBoxTopLinear(p)
	z := aesSBoxMiddleNonLinear(x7, y)
	sp := aesSBoxBottomLinear(z)
	return aesBitsliceUnpack(sp)
}

func aesBitslicePack(in [16]byte) [8]uint16 {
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
	return p
}

func aesSBoxTopLinear(p [8]uint16) (uint16, [22]uint16) {
	x0, x1, x2, x3, x4, x5, x6, x7 := p[0], p[1], p[2], p[3], p[4], p[5], p[6], p[7]
	var y [22]uint16
	y[14] = x3 ^ x5
	y[13] = x0 ^ x6
	y[9] = x0 ^ x3
	y[8] = x0 ^ x5
	t0 := x1 ^ x2
	y[1] = t0 ^ x7
	y[4] = y[1] ^ x3
	y[12] = y[13] ^ y[14]
	y[2] = y[1] ^ x0
	y[5] = y[1] ^ x6
	y[3] = y[5] ^ y[8]
	t1 := x4 ^ y[12]
	y[15] = t1 ^ x5
	y[20] = t1 ^ x1
	y[6] = y[15] ^ x7
	y[10] = y[15] ^ t0
	y[11] = y[20] ^ y[9]
	y[7] = x7 ^ y[11]
	y[17] = y[10] ^ y[11]
	y[19] = y[10] ^ y[8]
	y[16] = t0 ^ y[11]
	y[21] = y[13] ^ y[16]
	y[18] = x0 ^ y[16]
	return x7, y
}

func aesSBoxMiddleNonLinear(x7 uint16, y [22]uint16) [18]uint16 {
	t2 := y[12] & y[15]
	t4 := (y[3] & y[6]) ^ t2
	t6 := (y[4] & x7) ^ t2
	t7 := y[13] & y[16]
	t9 := (y[5] & y[1]) ^ t7
	t11 := (y[2] & y[7]) ^ t7
	t12 := y[9] & y[11]
	t14 := (y[14] & y[17]) ^ t12
	t16 := (y[8] & y[10]) ^ t12
	t21 := (t4 ^ t14) ^ y[20]
	t22 := (t6 ^ t16) ^ y[19]
	t23 := (t9 ^ t14) ^ y[21]
	t24 := (t11 ^ t16) ^ y[18]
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
	return [18]uint16{
		t44 & y[15], t37 & y[6], t33 & x7, t43 & y[16],
		t40 & y[1], t29 & y[7], t42 & y[11], t45 & y[17],
		t41 & y[10], t44 & y[12], t37 & y[3], t33 & y[4],
		t43 & y[13], t40 & y[5], t29 & y[2], t42 & y[9],
		t45 & y[14], t41 & y[8],
	}
}

func aesSBoxBottomLinear(z [18]uint16) [8]uint16 {
	t46 := z[15] ^ z[16]
	t47 := z[10] ^ z[11]
	t48 := z[5] ^ z[13]
	t49 := z[9] ^ z[10]
	t50 := z[2] ^ z[12]
	t51 := z[2] ^ z[5]
	t52 := z[7] ^ z[8]
	t53 := z[0] ^ z[3]
	t54 := z[6] ^ z[7]
	t55 := z[16] ^ z[17]
	t56 := z[12] ^ t48
	t57 := t50 ^ t53
	t58 := z[4] ^ t46
	t59 := z[3] ^ t54
	t60 := t46 ^ t57
	t61 := z[14] ^ t57
	t62 := t52 ^ t58
	t63 := t49 ^ t58
	t64 := z[4] ^ t59
	t65 := t61 ^ t62
	t66 := z[1] ^ t63

	s0 := t59 ^ t63
	s6 := ^(t56 ^ t62)
	s7 := ^(t48 ^ t60)
	t67 := t64 ^ t65
	s3 := t53 ^ t66
	s4 := t51 ^ t66
	s5 := t47 ^ t65
	s1 := ^(t64 ^ s3)
	s2 := ^(t55 ^ t67)
	return [8]uint16{s0, s1, s2, s3, s4, s5, s6, s7}
}

func aesBitsliceUnpack(sp [8]uint16) [16]byte {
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

func (s *aegisState) sealCMT(dst, pt, ad []byte) []byte {
	adDigest := hashADForAEGISCMT(ad)
	defer pqc.ClearBytes(adDigest[:])
	ret, out := sliceForAppend(dst, len(pt)+aegisTagSize)
	ptOut := out[:len(pt)]
	tagOut := out[len(pt):]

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
	return ret
}

func (s *aegisState) openCMT(dst, ctAndTag, ad []byte) ([]byte, error) {
	if len(ctAndTag) < aegisTagSize {
		return nil, pqc.ErrOpenFailed
	}
	adDigest := hashADForAEGISCMT(ad)
	defer pqc.ClearBytes(adDigest[:])
	ct := ctAndTag[:len(ctAndTag)-aegisTagSize]
	wantTag := ctAndTag[len(ct):]

	ret, ptOut := sliceForAppend(dst, len(ct))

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

	gotTag := s.finalize256(uint64(len(adDigest))*8, uint64(len(ct))*8)
	ok := subtle.ConstantTimeCompare(gotTag[:], wantTag)
	pqc.ClearBytes(gotTag[:])
	if ok != 1 {
		pqc.ClearBytes(ptOut)
		return nil, pqc.ErrOpenFailed
	}
	return ret, nil
}
