package aegis256

import (
	"encoding/binary"
	"math"
	"runtime"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/keccak"
	"gosuda.org/pqc/internal/secretmem"
	"gosuda.org/pqc/internal/slicealias"
	"gosuda.org/pqc/internal/subtleext"
)

var (
	constC0 = [16]byte{
		0x00, 0x01, 0x01, 0x02, 0x03, 0x05, 0x08, 0x0d,
		0x15, 0x22, 0x37, 0x59, 0x90, 0xe9, 0x79, 0x62,
	}
	constC1 = [16]byte{
		0xdb, 0x3d, 0x18, 0x55, 0x6d, 0xc2, 0x2f, 0xf1,
		0x20, 0x11, 0x31, 0x42, 0x73, 0xb5, 0x28, 0xdd,
	}
)

// Cipher holds a 256-bit AEGIS-256 key on the stack for zero-allocation Seal/Open calls.
type Cipher struct {
	key [KeySize]byte
}

// New constructs a stack-allocatable AEGIS-256 Cipher from key.
func New(key *[KeySize]byte) Cipher {
	return Cipher{key: *key}
}

// Clear wipes key material from c.
//
//go:noinline
func (c *Cipher) Clear() {
	clear(c.key[:])
	runtime.KeepAlive(c)
}

type state [6][16]byte

//go:noinline
func (s *state) clear() {
	for i := range 6 {
		clear(s[i][:])
	}
	runtime.KeepAlive(s)
}

//ct:strict
//go:noinline
func xor16(a, b [16]byte) [16]byte {
	var out [16]byte
	for i := range 16 { // ct:public-loop
		out[i] = a[i] ^ b[i]
	}
	return out
}

//ct:strict
//go:noinline
func and16(a, b [16]byte) [16]byte {
	var out [16]byte
	for i := range 16 { // ct:public-loop
		out[i] = a[i] & b[i]
	}
	return out
}

//ct:strict
//go:noinline
func (s *state) update(m [16]byte) {
	aegisUpdateArch(s, m)
}

//ct:strict
//go:noinline
func clearBlock16(b *[16]byte) {
	for i := range 16 { // ct:public-loop
		b[i] = 0
	}
	runtime.KeepAlive(b)
}

//ct:strict
//go:noinline
func (s *state) init(key *[KeySize]byte, nonce *[NonceSize]byte) {
	var k0, k1, n0, n1 [16]byte
	for i := range 16 { // ct:public-loop
		k0[i] = key[i]
		k1[i] = key[16+i]
		n0[i] = nonce[i]
		n1[i] = nonce[16+i]
	}
	k0n0 := xor16(k0, n0)
	k1n1 := xor16(k1, n1)

	s[0] = k0n0
	s[1] = k1n1
	s[2] = constC1
	s[3] = constC0
	s[4] = xor16(k0, constC0)
	s[5] = xor16(k1, constC1)

	for range 4 { // ct:public-loop
		s.update(k0)
		s.update(k1)
		s.update(k0n0)
		s.update(k1n1)
	}
	clearBlock16(&k0)
	clearBlock16(&k1)
	clearBlock16(&n0)
	clearBlock16(&n1)
	clearBlock16(&k0n0)
	clearBlock16(&k1n1)
}

//ct:strict
//go:noinline
func (s *state) keystream() [16]byte {
	return xor16(xor16(s[1], s[4]), xor16(s[5], and16(s[2], s[3])))
}

//ct:strict
//go:noinline
func (s *state) finalize256(adBitLen, msgBitLen uint64) [TagSize256]byte {
	var lenBlk [16]byte
	binary.LittleEndian.PutUint64(lenBlk[0:8], adBitLen)
	binary.LittleEndian.PutUint64(lenBlk[8:16], msgBitLen)
	t := xor16(s[3], lenBlk)
	for range 7 { // ct:public-loop
		s.update(t)
	}
	t0 := xor16(xor16(s[0], s[1]), s[2])
	t1 := xor16(xor16(s[3], s[4]), s[5])
	var tag [TagSize256]byte
	for i := range 16 { // ct:public-loop
		tag[i] = t0[i]
		tag[16+i] = t1[i]
	}
	return tag
}

//ct:strict
//go:noinline
func (s *state) finalize128(adBitLen, msgBitLen uint64) [TagSize128]byte {
	var lenBlk [16]byte
	binary.LittleEndian.PutUint64(lenBlk[0:8], adBitLen)
	binary.LittleEndian.PutUint64(lenBlk[8:16], msgBitLen)
	t := xor16(s[3], lenBlk)
	for range 7 { // ct:public-loop
		s.update(t)
	}
	return xor16(xor16(xor16(s[0], s[1]), xor16(s[2], s[3])), xor16(s[4], s[5]))
}

func (s *state) absorbAD(ad []byte) {
	plan, ok := aegisComputeBlockPlan(int64(len(ad)))
	if !ok {
		panic("aegis256: AD length exceeds RFC 10032 maximum")
	}
	var blk [aegisBlockSize]byte
	for b := int64(0); b < plan.fullBlocks; b++ {
		if !aegisCopyFullBlock(&blk, ad) {
			panic("aegis256: short AD full block")
		}
		s.update(blk)
		ad = ad[aegisBlockSize:]
	}
	if plan.remBytes > 0 {
		if !aegisPadLastBlock(&blk, ad) {
			panic("aegis256: invalid AD tail block")
		}
		s.update(blk)
	}
	subtleext.ClearBytes(blk[:])
}

func (s *state) encTailBlock(dst, plaintext []byte, xi *[aegisBlockSize]byte) {
	if !aegisPadLastBlock(xi, plaintext) {
		panic("aegis256: invalid plaintext tail block")
	}
	z := s.keystream()
	ci := xor16(*xi, z)
	if !aegisWriteBlock(dst, &ci, len(plaintext)) {
		panic("aegis256: short ciphertext tail buffer")
	}
	s.update(*xi)
}

func (s *state) encBlocks(dst, plaintext []byte) {
	if len(dst) != len(plaintext) {
		panic("aegis256: destination length mismatch")
	}
	plan, ok := aegisComputeBlockPlan(int64(len(plaintext)))
	if !ok {
		panic("aegis256: plaintext length exceeds RFC 10032 maximum")
	}
	var xi [aegisBlockSize]byte
	for b := int64(0); b < plan.fullBlocks; b++ {
		if !aegisCopyFullBlock(&xi, plaintext) {
			panic("aegis256: short plaintext full block")
		}
		z := s.keystream()
		ci := xor16(xi, z)
		if !aegisWriteBlock(dst, &ci, aegisBlockSize) {
			panic("aegis256: short ciphertext full block")
		}
		s.update(xi)
		dst = dst[aegisBlockSize:]
		plaintext = plaintext[aegisBlockSize:]
	}
	if plan.remBytes > 0 {
		s.encTailBlock(dst, plaintext, &xi)
	}
	subtleext.ClearBytes(xi[:])
}

func (s *state) decTailBlock(dst, ciphertext []byte, ci, xi *[aegisBlockSize]byte) {
	rem := len(ciphertext)
	if !aegisPadLastBlock(ci, ciphertext) {
		panic("aegis256: invalid ciphertext tail block")
	}
	z := s.keystream()
	*xi = xor16(*ci, z)
	if !aegisWriteBlock(dst, xi, rem) || !aegisZeroPadTail(xi, rem) {
		panic("aegis256: invalid plaintext tail write")
	}
	s.update(*xi)
}

func (s *state) decBlocks(dst, ciphertext []byte) {
	if len(dst) != len(ciphertext) {
		panic("aegis256: destination length mismatch")
	}
	plan, ok := aegisComputeBlockPlan(int64(len(ciphertext)))
	if !ok {
		panic("aegis256: ciphertext length exceeds RFC 10032 maximum")
	}
	var ci, xi [aegisBlockSize]byte
	for b := int64(0); b < plan.fullBlocks; b++ {
		if !aegisCopyFullBlock(&ci, ciphertext) {
			panic("aegis256: short ciphertext full block")
		}
		z := s.keystream()
		xi = xor16(ci, z)
		if !aegisWriteBlock(dst, &xi, aegisBlockSize) {
			panic("aegis256: short plaintext full block")
		}
		s.update(xi)
		dst = dst[aegisBlockSize:]
		ciphertext = ciphertext[aegisBlockSize:]
	}
	if plan.remBytes > 0 {
		s.decTailBlock(dst, ciphertext, &ci, &xi)
	}
	subtleext.ClearBytes(ci[:])
	subtleext.ClearBytes(xi[:])
}

func inexactOverlap(x, y []byte) bool {
	return slicealias.InexactOverlap(x, y)
}

func sliceForAppend(in []byte, n int) (head, tail []byte) {
	base := len(in)
	total, ok := aegisCheckedAddLen(base, n, math.MaxInt)
	if !ok || total < 0 {
		panic("aegis256: output buffer length overflow")
	}
	if cap(in) >= total {
		head = in[:total]
	} else {
		head = make([]byte, total)
		copy(head, in)
	}
	if base > len(head) {
		panic("aegis256: invalid slice bounds")
	}
	return head, head[base:]
}

func prepareSealBuffers(dst, plaintext []byte, tagSize int) (ret, ptOut, tagOut []byte) {
	ptLen := len(plaintext)
	totalOut, ok := aegisCheckedAddLen(ptLen, tagSize, math.MaxInt)
	if !ok {
		panic("aegis256: plaintext too large")
	}
	ret, out := sliceForAppend(dst, totalOut)
	if inexactOverlap(out, plaintext) {
		panic("aegis256: invalid buffer overlap")
	}
	if ptLen > len(out) {
		panic("aegis256: short output buffer")
	}
	return ret, out[:ptLen], out[ptLen:]
}

// SealRaw256 encrypts plaintext and authenticates ad using RFC 10032 AEGIS-256 with a 256-bit tag.
func (c *Cipher) SealRaw256(dst []byte, nonce *[NonceSize]byte, plaintext, ad []byte) []byte {
	plan, ok := aegisPrepareAEADPlan(aegisPlanRequest{
		keyLen:   KeySize,
		nonceLen: NonceSize,
		tagSize:  TagSize256,
		adLen:    int64(len(ad)),
		msgLen:   int64(len(plaintext)),
	})
	if !ok {
		panic("aegis256: input exceeds RFC 10032 maximum length")
	}
	ret, ptOut, tagOut := prepareSealBuffers(dst, plaintext, int(plan.tagSize))
	secretmem.Do(func() {
		var s state
		s.init(&c.key, nonce)
		s.absorbAD(ad)
		s.encBlocks(ptOut, plaintext)
		tag := s.finalize256(plan.adBits, plan.msgBits)
		copy(tagOut, tag[:])
		subtleext.Clear32(&tag)
		s.clear()
	})
	return ret
}

// SealRaw128 encrypts plaintext and authenticates ad using RFC 10032 AEGIS-256 with a 128-bit tag.
func (c *Cipher) SealRaw128(dst []byte, nonce *[NonceSize]byte, plaintext, ad []byte) []byte {
	plan, ok := aegisPrepareAEADPlan(aegisPlanRequest{
		keyLen:   KeySize,
		nonceLen: NonceSize,
		tagSize:  TagSize128,
		adLen:    int64(len(ad)),
		msgLen:   int64(len(plaintext)),
	})
	if !ok {
		panic("aegis256: input exceeds RFC 10032 maximum length")
	}
	ret, ptOut, tagOut := prepareSealBuffers(dst, plaintext, int(plan.tagSize))
	secretmem.Do(func() {
		var s state
		s.init(&c.key, nonce)
		s.absorbAD(ad)
		s.encBlocks(ptOut, plaintext)
		tag128 := s.finalize128(plan.adBits, plan.msgBits)
		copy(tagOut, tag128[:])
		subtleext.ClearBytes(tag128[:])
		s.clear()
	})
	return ret
}

func prepareOpen256(ciphertextAndTag, ad []byte) (aegisAEADPlan, []byte, [TagSize256]byte, error) {
	var wantTag [TagSize256]byte
	if len(ciphertextAndTag) < TagSize256 {
		return aegisAEADPlan{}, nil, wantTag, pqc.ErrOpenFailed
	}
	ctLen64, _, splitOK := aegisOpenSplitBounds(int64(len(ciphertextAndTag)), TagSize256)
	if !splitOK {
		return aegisAEADPlan{}, nil, wantTag, pqc.ErrMessageTooLarge
	}
	plan, planOK := aegisPrepareAEADPlan(aegisPlanRequest{
		keyLen:   KeySize,
		nonceLen: NonceSize,
		tagSize:  TagSize256,
		adLen:    int64(len(ad)),
		msgLen:   ctLen64,
	})
	if !planOK {
		return aegisAEADPlan{}, nil, wantTag, pqc.ErrMessageTooLarge
	}
	ctLen := len(ciphertextAndTag) - TagSize256
	ct := ciphertextAndTag[:ctLen]
	if !aegisExtractTag256(&wantTag, ciphertextAndTag[ctLen:]) {
		return aegisAEADPlan{}, nil, wantTag, pqc.ErrOpenFailed
	}
	return plan, ct, wantTag, nil
}

// OpenRaw256 decrypts ciphertext || tag(32B) using RFC 10032 AEGIS-256 with a 256-bit tag.
func (c *Cipher) OpenRaw256(dst []byte, nonce *[NonceSize]byte, ciphertextAndTag, ad []byte) ([]byte, error) {
	plan, ct, wantTag, err := prepareOpen256(ciphertextAndTag, ad)
	if err != nil {
		return nil, err
	}
	ret, pt := sliceForAppend(dst, len(ct))
	if inexactOverlap(pt, ciphertextAndTag) {
		panic("aegis256: invalid buffer overlap")
	}
	var eq uint8
	secretmem.Do(func() {
		var s state
		s.init(&c.key, nonce)
		s.absorbAD(ad)
		s.decBlocks(pt, ct)
		gotTag := s.finalize256(plan.adBits, plan.msgBits)
		eq = subtleext.Equal32(&gotTag, &wantTag)
		subtleext.Clear32(&gotTag)
		subtleext.Clear32(&wantTag)
		s.clear()
	})
	accept, zeroizePT := aegisOpenTagDecision(eq)
	if !accept {
		if zeroizePT {
			subtleext.ClearBytes(pt)
		}
		return nil, pqc.ErrOpenFailed
	}
	return ret, nil
}

func hashADForCMT(ad []byte) [64]byte {
	var dom [len(domainAEGIS256CMTAD)]byte
	copy(dom[:], domainAEGIS256CMTAD)
	h := keccak.NewSHA3512()
	h.Write(dom[:])
	h.Write(ad)
	var digest [64]byte
	h.Read(digest[:])
	h.Zeroize()
	return digest
}

// SealCMT implements AEGIS-256-CMT by pre-hashing ad with SHA3-512 before RFC 10032 AEGIS-256.
func (c *Cipher) SealCMT(dst []byte, nonce *[NonceSize]byte, plaintext, ad []byte) []byte {
	digest := hashADForCMT(ad)
	ret := c.SealRaw256(dst, nonce, plaintext, digest[:])
	subtleext.ClearBytes(digest[:])
	return ret
}

// OpenCMT decrypts and verifies an AEGIS-256-CMT ciphertext || tag(32B).
func (c *Cipher) OpenCMT(dst []byte, nonce *[NonceSize]byte, ciphertextAndTag, ad []byte) ([]byte, error) {
	digest := hashADForCMT(ad)
	ret, err := c.OpenRaw256(dst, nonce, ciphertextAndTag, digest[:])
	subtleext.ClearBytes(digest[:])
	return ret, err
}
