// Package aesgcmsiv implements RFC 8452 AES-256-GCM-SIV with constant-time POLYVAL.
package aesgcmsiv

import (
	"crypto/aes"
	"crypto/cipher"
	"encoding/binary"
	"math"
	"runtime"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/secretmem"
	"gosuda.org/pqc/internal/slicealias"
	"gosuda.org/pqc/internal/subtleext"
)

const (
	// KeySize is the AES-256-GCM-SIV key size in bytes.
	KeySize = 32
	// NonceSize is the AES-256-GCM-SIV nonce size in bytes.
	NonceSize = 12
	// TagSize is the AES-256-GCM-SIV authentication tag size in bytes.
	TagSize = 16

	// RFC 8452 Section 6 limits AAD and plaintext lengths to 2^36 bytes.
	maxRFC8452Bytes uint64 = 1 << 36
	// polyvalInvXHi encodes x^127 + x^126 + x^125 + x^120 (x^-1 mod x^128+x^127+x^126+x^121+1).
	polyvalInvXHi uint64 = 0xE100000000000000
)

// Cipher holds an AES-256-GCM-SIV key on the stack.
type Cipher struct {
	key [KeySize]byte
}

// New constructs a stack-allocatable AES-256-GCM-SIV Cipher from key.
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

type u128 struct {
	lo uint64
	hi uint64
}

// polyvalMul computes dot(a, b) = a * b * x^-128 mod (x^128 + x^127 + x^126 + x^121 + 1)
// in constant time using little-endian 64-bit limbs.
//
//ct:strict
//go:noinline
func polyvalMul(a, b *[16]byte) [16]byte {
	av := u128{
		lo: binary.LittleEndian.Uint64(a[0:8]),
		hi: binary.LittleEndian.Uint64(a[8:16]),
	}
	b0 := binary.LittleEndian.Uint64(b[0:8])
	b1 := binary.LittleEndian.Uint64(b[8:16])

	var z u128
	z = polyvalMulHalf(z, av, b0)
	z = polyvalMulHalf(z, av, b1)

	var out [16]byte
	binary.LittleEndian.PutUint64(out[0:8], z.lo)
	binary.LittleEndian.PutUint64(out[8:16], z.hi)
	return out
}

//ct:strict
//go:noinline
func polyvalMulHalf(z, a u128, limb uint64) u128 {
	for range 64 { // ct:public-loop
		bitMask := uint64(0) - (limb & 1)
		limb >>= 1
		z.lo ^= a.lo & bitMask
		z.hi ^= a.hi & bitMask
		redMask := uint64(0) - (z.lo & 1)
		z.lo = (z.lo >> 1) | (z.hi << 63)
		z.hi = (z.hi >> 1) ^ (polyvalInvXHi & redMask)
	}
	return z
}

//ct:strict
//go:noinline
func xorBlock16(dst, src *[16]byte) {
	for i := range 16 { // ct:public-loop
		dst[i] ^= src[i]
	}
}

//ct:strict
//go:noinline
func equal16(a, b *[16]byte) uint8 {
	var diff uint8
	for i := range 16 { // ct:public-loop
		diff |= a[i] ^ b[i]
	}
	return subtleext.IsZeroU8(diff)
}

type polyvalState struct {
	h [16]byte
	s [16]byte
}

func (p *polyvalState) updateBlock(blk *[16]byte) {
	xorBlock16(&p.s, blk)
	p.s = polyvalMul(&p.s, &p.h)
}

func (p *polyvalState) updatePadded(data []byte) {
	var blk [16]byte
	for len(data) >= 16 {
		copy(blk[:], data[:16])
		p.updateBlock(&blk)
		data = data[16:]
	}
	if len(data) > 0 {
		blk = [16]byte{}
		copy(blk[:], data)
		p.updateBlock(&blk)
	}
	subtleext.ClearBytes(blk[:])
}

//go:noinline
func (p *polyvalState) clear() {
	subtleext.ClearBytes(p.h[:])
	subtleext.ClearBytes(p.s[:])
}

func deriveSubKeys(base cipher.Block, nonce *[NonceSize]byte, authKey *[16]byte, encKey *[32]byte) {
	var inBlk, outBlk [16]byte
	copy(inBlk[4:16], nonce[:])
	var raw [48]byte
	for i := range uint32(6) {
		binary.LittleEndian.PutUint32(inBlk[0:4], i)
		base.Encrypt(outBlk[:], inBlk[:])
		copy(raw[i*8:i*8+8], outBlk[0:8])
	}
	copy(authKey[:], raw[0:16])
	copy(encKey[:], raw[16:48])
	subtleext.ClearBytes(raw[:])
	subtleext.ClearBytes(inBlk[:])
	subtleext.ClearBytes(outBlk[:])
}

type tagInputs struct {
	authKey   *[16]byte
	nonce     *[NonceSize]byte
	aad       []byte
	plaintext []byte
}

func computeTag(encBlock cipher.Block, in tagInputs) [TagSize]byte {
	pv := polyvalState{h: *in.authKey}
	pv.updatePadded(in.aad)
	pv.updatePadded(in.plaintext)

	var lenBlk [16]byte
	binary.LittleEndian.PutUint64(lenBlk[0:8], uint64(len(in.aad))*8)
	binary.LittleEndian.PutUint64(lenBlk[8:16], uint64(len(in.plaintext))*8)
	pv.updateBlock(&lenBlk)

	var s [16]byte
	copy(s[:], pv.s[:])
	for i := range NonceSize {
		s[i] ^= in.nonce[i]
	}
	s[15] &^= 0x80

	var tag [TagSize]byte
	encBlock.Encrypt(tag[:], s[:])
	pv.clear()
	subtleext.ClearBytes(lenBlk[:])
	subtleext.ClearBytes(s[:])
	return tag
}

func ctrXOR(encBlock cipher.Block, tag *[TagSize]byte, dst, src []byte) {
	if len(dst) != len(src) {
		panic("aesgcmsiv: destination length mismatch")
	}
	var ctr, ks [16]byte
	copy(ctr[:], tag[:])
	ctr[15] |= 0x80

	for len(src) >= 16 {
		if len(dst) < 16 {
			break
		}
		encBlock.Encrypt(ks[:], ctr[:])
		for i := range 16 {
			dst[i] = src[i] ^ ks[i]
		}
		incCounterLE32(&ctr)
		dst = dst[16:]
		src = src[16:]
	}
	if rem := len(src); rem > 0 && rem <= len(dst) && rem <= len(ks) {
		encBlock.Encrypt(ks[:], ctr[:])
		for i := range rem {
			dst[i] = src[i] ^ ks[i]
		}
	}
	subtleext.ClearBytes(ctr[:])
	subtleext.ClearBytes(ks[:])
}

func incCounterLE32(ctr *[16]byte) {
	c := binary.LittleEndian.Uint32(ctr[0:4])
	binary.LittleEndian.PutUint32(ctr[0:4], c+1)
}

func checkLength(n int) {
	if n < 0 || uint64(n) > maxRFC8452Bytes {
		panic("aesgcmsiv: input exceeds RFC 8452 maximum length")
	}
}

func sliceForAppend(in []byte, n int) (head, tail []byte) {
	base := len(in)
	if n < 0 || base > math.MaxInt-n {
		panic("aesgcmsiv: output buffer length overflow")
	}
	total := base + n
	if total >= 0 && cap(in) >= total {
		head = in[:total]
	} else {
		head = make([]byte, total)
		copy(head, in)
	}
	if base > len(head) {
		panic("aesgcmsiv: invalid slice bounds")
	}
	return head, head[base:]
}

// Seal encrypts and authenticates plaintext with RFC 8452 AES-256-GCM-SIV,
// appending ciphertext || tag(16B) to dst.
func (c *Cipher) Seal(dst []byte, nonce *[NonceSize]byte, plaintext, aad []byte) []byte {
	checkLength(len(aad))
	checkLength(len(plaintext))
	ptLen := len(plaintext)
	ret, out := sliceForAppend(dst, ptLen+TagSize)
	if slicealias.InexactOverlap(out, plaintext) {
		panic("aesgcmsiv: invalid buffer overlap")
	}
	if ptLen > len(out) {
		panic("aesgcmsiv: short output buffer")
	}
	ctOut, tagOut := out[:ptLen], out[ptLen:]

	secretmem.Do(func() {
		base, err := aes.NewCipher(c.key[:])
		if err != nil {
			panic("aesgcmsiv: invalid key length")
		}
		var authKey [16]byte
		var encKey [32]byte
		deriveSubKeys(base, nonce, &authKey, &encKey)
		encBlock, err := aes.NewCipher(encKey[:])
		if err != nil {
			panic("aesgcmsiv: invalid derived key length")
		}
		tag := computeTag(encBlock, tagInputs{authKey: &authKey, nonce: nonce, aad: aad, plaintext: plaintext})
		ctrXOR(encBlock, &tag, ctOut, plaintext)
		copy(tagOut, tag[:])
		subtleext.ClearBytes(tag[:])
		subtleext.ClearBytes(authKey[:])
		subtleext.Clear32(&encKey)
	})
	return ret
}

// Open decrypts and authenticates ciphertext || tag(16B) with RFC 8452 AES-256-GCM-SIV.
func (c *Cipher) Open(dst []byte, nonce *[NonceSize]byte, ciphertextAndTag, aad []byte) ([]byte, error) {
	if len(ciphertextAndTag) < TagSize {
		return nil, pqc.ErrOpenFailed
	}
	ct := ciphertextAndTag[:len(ciphertextAndTag)-TagSize]
	if uint64(len(aad)) > maxRFC8452Bytes || uint64(len(ct)) > maxRFC8452Bytes {
		return nil, pqc.ErrMessageTooLarge
	}

	var wantTag [TagSize]byte
	copy(wantTag[:], ciphertextAndTag[len(ct):])

	ret, pt := sliceForAppend(dst, len(ct))
	if slicealias.InexactOverlap(pt, ciphertextAndTag) || slicealias.AnyOverlap(pt, aad) {
		return nil, pqc.ErrInvalidInput
	}
	var ok uint8
	secretmem.Do(func() {
		base, err := aes.NewCipher(c.key[:])
		if err != nil {
			panic("aesgcmsiv: invalid key length")
		}
		var authKey [16]byte
		var encKey [32]byte
		deriveSubKeys(base, nonce, &authKey, &encKey)
		encBlock, err := aes.NewCipher(encKey[:])
		if err != nil {
			panic("aesgcmsiv: invalid derived key length")
		}
		ctrXOR(encBlock, &wantTag, pt, ct)
		gotTag := computeTag(encBlock, tagInputs{authKey: &authKey, nonce: nonce, aad: aad, plaintext: pt})
		ok = equal16(&gotTag, &wantTag)
		subtleext.ClearBytes(gotTag[:])
		subtleext.ClearBytes(wantTag[:])
		subtleext.ClearBytes(authKey[:])
		subtleext.Clear32(&encKey)
	})
	if ok != 1 {
		subtleext.ClearBytes(pt)
		return nil, pqc.ErrOpenFailed
	}
	return ret, nil
}
