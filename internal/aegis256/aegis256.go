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

const (
	// KeySize is the AEGIS-256 key size in bytes.
	KeySize = 32
	// NonceSize is the AEGIS-256 nonce size in bytes.
	NonceSize = 32
	// TagSize128 is the 128-bit authentication tag size in bytes.
	TagSize128 = 16
	// TagSize256 is the 256-bit authentication tag size in bytes.
	TagSize256 = 32

	maxRFC10032Bytes = uint64(1)<<61 - 1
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
	cmtADPrefix = [26]byte{
		'g', 'o', 's', 'u', 'd', 'a', '.', 'p', 'q', 'c', '.',
		'a', 'e', 'g', 'i', 's', '2', '5', '6', 'c', 'm', 't',
		'.', 'a', 'd', '.',
	}
	cmtADVersion = [2]byte{'v', '1'}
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
	subtleext.ClearBytes(blk[:])
}

func (s *state) encBlocks(dst, plaintext []byte) {
	if len(dst) != len(plaintext) {
		panic("aegis256: destination length mismatch")
	}
	var xi [16]byte
	for len(plaintext) >= 16 {
		if len(dst) < 16 {
			break
		}
		copy(xi[:], plaintext[:16])
		z := s.keystream()
		ci := xor16(xi, z)
		copy(dst[:16], ci[:])
		s.update(xi)
		dst = dst[16:]
		plaintext = plaintext[16:]
	}
	if len(plaintext) > 0 {
		xi = [16]byte{}
		copy(xi[:], plaintext)
		z := s.keystream()
		ci := xor16(xi, z)
		copy(dst, ci[:])
		s.update(xi)
	}
	subtleext.ClearBytes(xi[:])
}

func (s *state) decBlocks(dst, ciphertext []byte) {
	if len(dst) != len(ciphertext) {
		panic("aegis256: destination length mismatch")
	}
	var ci, xi [16]byte
	for len(ciphertext) >= 16 {
		if len(dst) < 16 {
			break
		}
		copy(ci[:], ciphertext[:16])
		z := s.keystream()
		xi = xor16(ci, z)
		copy(dst[:16], xi[:])
		s.update(xi)
		dst = dst[16:]
		ciphertext = ciphertext[16:]
	}
	if rem := len(ciphertext); rem > 0 {
		ci = [16]byte{}
		copy(ci[:], ciphertext)
		z := s.keystream()
		xi = xor16(ci, z)
		copy(dst, xi[:])
		if rem < 16 {
			clear(xi[rem:])
		}
		s.update(xi)
	}
	subtleext.ClearBytes(ci[:])
	subtleext.ClearBytes(xi[:])
}

func inexactOverlap(x, y []byte) bool {
	return slicealias.InexactOverlap(x, y)
}

func sliceForAppend(in []byte, n int) (head, tail []byte) {
	base := len(in)
	if n < 0 || base > math.MaxInt-n {
		panic("aegis256: output buffer length overflow")
	}
	total := base + n
	if total >= 0 && cap(in) >= total {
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

func checkBitLength(n int) uint64 {
	if n < 0 {
		panic("aegis256: negative slice length")
	}
	u := uint64(n)
	if u > maxRFC10032Bytes {
		panic("aegis256: input exceeds RFC 10032 maximum length")
	}
	return u * 8
}

func prepareSealBuffers(dst, plaintext []byte, tagSize int) (ret, ptOut, tagOut []byte) {
	ptLen := len(plaintext)
	if ptLen > math.MaxInt-tagSize {
		panic("aegis256: plaintext too large")
	}
	ret, out := sliceForAppend(dst, ptLen+tagSize)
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
	adBits, ptBits := checkBitLength(len(ad)), checkBitLength(len(plaintext))
	ret, ptOut, tagOut := prepareSealBuffers(dst, plaintext, TagSize256)
	secretmem.Do(func() {
		var s state
		s.init(&c.key, nonce)
		s.absorbAD(ad)
		s.encBlocks(ptOut, plaintext)
		tag := s.finalize256(adBits, ptBits)
		copy(tagOut, tag[:])
		subtleext.Clear32(&tag)
		s.clear()
	})
	return ret
}

// SealRaw128 encrypts plaintext and authenticates ad using RFC 10032 AEGIS-256 with a 128-bit tag.
func (c *Cipher) SealRaw128(dst []byte, nonce *[NonceSize]byte, plaintext, ad []byte) []byte {
	adBits, ptBits := checkBitLength(len(ad)), checkBitLength(len(plaintext))
	ret, ptOut, tagOut := prepareSealBuffers(dst, plaintext, TagSize128)
	secretmem.Do(func() {
		var s state
		s.init(&c.key, nonce)
		s.absorbAD(ad)
		s.encBlocks(ptOut, plaintext)
		tag128 := s.finalize128(adBits, ptBits)
		copy(tagOut, tag128[:])
		subtleext.ClearBytes(tag128[:])
		s.clear()
	})
	return ret
}

// OpenRaw256 decrypts ciphertext || tag(32B) using RFC 10032 AEGIS-256 with a 256-bit tag.
func (c *Cipher) OpenRaw256(dst []byte, nonce *[NonceSize]byte, ciphertextAndTag, ad []byte) ([]byte, error) {
	if len(ciphertextAndTag) < TagSize256 {
		return nil, pqc.ErrOpenFailed
	}
	ctLen := len(ciphertextAndTag) - TagSize256
	if uint64(len(ad)) > maxRFC10032Bytes || uint64(ctLen) > maxRFC10032Bytes {
		return nil, pqc.ErrMessageTooLarge
	}
	adBits := uint64(len(ad)) * 8
	ptBits := uint64(ctLen) * 8

	ct := ciphertextAndTag[:ctLen]
	var wantTag [TagSize256]byte
	copy(wantTag[:], ciphertextAndTag[ctLen:])

	ret, pt := sliceForAppend(dst, ctLen)
	if inexactOverlap(pt, ciphertextAndTag) {
		panic("aegis256: invalid buffer overlap")
	}
	var ok uint8
	secretmem.Do(func() {
		var s state
		s.init(&c.key, nonce)
		s.absorbAD(ad)
		s.decBlocks(pt, ct)
		gotTag := s.finalize256(adBits, ptBits)
		ok = subtleext.Equal32(&gotTag, &wantTag)
		subtleext.Clear32(&gotTag)
		subtleext.Clear32(&wantTag)
		s.clear()
	})
	if ok != 1 {
		subtleext.ClearBytes(pt)
		return nil, pqc.ErrOpenFailed
	}
	return ret, nil
}

func hashADForCMT(ad []byte) [64]byte {
	h := keccak.NewSHA3512()
	h.Write(cmtADPrefix[:])
	h.Write(cmtADVersion[:])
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
