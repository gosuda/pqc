// Package aesgcmsiv implements RFC 8452 AES-256-GCM-SIV with constant-time POLYVAL.
package aesgcmsiv

import (
	"crypto/aes"
	"crypto/cipher"
	"encoding/binary"
	"math"
	"runtime"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/kernels"
	"gosuda.org/pqc/internal/secretmem"
	"gosuda.org/pqc/internal/slicealias"
	"gosuda.org/pqc/internal/subtleext"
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
		bit := limb & 1
		limb >>= 1
		nextLo := kernels.PolyvalMulStepLo(z.lo, z.hi, a.lo, a.hi, bit)
		nextHi := kernels.PolyvalMulStepHi(z.lo, z.hi, a.lo, a.hi, bit)
		z.lo = nextLo
		z.hi = nextHi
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
	plan, ok := gcmsivComputeBlockPlan(int64(len(data)))
	if !ok {
		panic("aesgcmsiv: input exceeds RFC 8452 maximum length")
	}
	var blk [gcmsivBlockSize]byte
	for b := int64(0); b < plan.fullBlocks; b++ {
		if !gcmsivCopyFullBlock(&blk, data) {
			panic("aesgcmsiv: short polyval full block")
		}
		p.updateBlock(&blk)
		data = data[gcmsivBlockSize:]
	}
	if plan.remBytes > 0 {
		if !gcmsivPadLastBlock(&blk, data) {
			panic("aesgcmsiv: invalid polyval tail block")
		}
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
	var inBlk, outBlk [gcmsivBlockSize]byte
	var raw [gcmsivSubKeyBytes]byte
	for i := range gcmsivSubKeyBlocks {
		if !gcmsivInitKDFBlock(&inBlk, nonce, i) {
			panic("aesgcmsiv: invalid KDF block index")
		}
		base.Encrypt(outBlk[:], inBlk[:])
		if !gcmsivCopyKDFHalf(&raw, &outBlk, i) {
			panic("aesgcmsiv: invalid KDF half index")
		}
	}
	gcmsivSplitDerivedKeys(&raw, authKey, encKey)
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

	var lenBlk [gcmsivBlockSize]byte
	if !gcmsivEncodeLengthBlock(&lenBlk, int64(len(in.aad)), int64(len(in.plaintext))) {
		panic("aesgcmsiv: input exceeds RFC 8452 maximum length")
	}
	pv.updateBlock(&lenBlk)

	var s [gcmsivBlockSize]byte
	gcmsivMaskTagPreimage(&s, &pv.s, in.nonce)

	var tag [TagSize]byte
	encBlock.Encrypt(tag[:], s[:])
	pv.clear()
	subtleext.ClearBytes(lenBlk[:])
	subtleext.ClearBytes(s[:])
	return tag
}

func ctrXORTail(encBlock cipher.Block, ctr *[gcmsivBlockSize]byte, dst, src []byte) {
	var blk [gcmsivBlockSize]byte
	if !gcmsivPadLastBlock(&blk, src) {
		panic("aesgcmsiv: invalid CTR tail block")
	}
	var ks [gcmsivBlockSize]byte
	encBlock.Encrypt(ks[:], ctr[:])
	xorBlock16(&blk, &ks)
	if !gcmsivWriteBlock(dst, &blk, len(src)) {
		panic("aesgcmsiv: short CTR tail output")
	}
	subtleext.ClearBytes(blk[:])
	subtleext.ClearBytes(ks[:])
}

func ctrXOR(encBlock cipher.Block, tag *[TagSize]byte, dst, src []byte) {
	if len(dst) != len(src) {
		panic("aesgcmsiv: destination length mismatch")
	}
	plan, ok := gcmsivComputeBlockPlan(int64(len(src)))
	if !ok {
		panic("aesgcmsiv: CTR input exceeds RFC 8452 maximum length")
	}
	var ctr, ks, blk [gcmsivBlockSize]byte
	gcmsivInitCounterBlock(&ctr, tag)

	for b := int64(0); b < plan.fullBlocks; b++ {
		if !gcmsivCopyFullBlock(&blk, src) {
			panic("aesgcmsiv: short CTR full block")
		}
		encBlock.Encrypt(ks[:], ctr[:])
		xorBlock16(&blk, &ks)
		if !gcmsivWriteBlock(dst, &blk, gcmsivBlockSize) {
			panic("aesgcmsiv: short CTR full output")
		}
		incCounterLE32(&ctr)
		dst = dst[gcmsivBlockSize:]
		src = src[gcmsivBlockSize:]
	}
	if plan.remBytes > 0 {
		ctrXORTail(encBlock, &ctr, dst, src)
	}
	subtleext.ClearBytes(blk[:])
	subtleext.ClearBytes(ctr[:])
	subtleext.ClearBytes(ks[:])
}

func incCounterLE32(ctr *[16]byte) {
	gcmsivIncCounterLE32(ctr)
}

func checkLength(n int) {
	if _, ok := gcmsivCheckedByteLen(int64(n)); !ok {
		panic("aesgcmsiv: input exceeds RFC 8452 maximum length")
	}
}

func sliceForAppend(in []byte, n int) (head, tail []byte) {
	base := len(in)
	total, ok := gcmsivCheckedAddLen(base, n, math.MaxInt)
	if !ok || total < 0 {
		panic("aesgcmsiv: output buffer length overflow")
	}
	if cap(in) >= total {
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
	if !validGCMSIVParams(len(c.key), len(nonce), TagSize) {
		panic("aesgcmsiv: invalid key length")
	}
	checkLength(len(aad))
	checkLength(len(plaintext))
	ptLen := len(plaintext)
	totalOut, okOut := gcmsivCheckedAddLen(ptLen, TagSize, math.MaxInt)
	if !okOut {
		panic("aesgcmsiv: output buffer length overflow")
	}
	ret, out := sliceForAppend(dst, totalOut)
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

func prepareOpen(ciphertextAndTag, aad []byte, keyLen, nonceLen int) ([]byte, [TagSize]byte, error) {
	var wantTag [TagSize]byte
	if !validGCMSIVParams(keyLen, nonceLen, TagSize) {
		return nil, wantTag, pqc.ErrInvalidKey
	}
	if len(ciphertextAndTag) < TagSize {
		return nil, wantTag, pqc.ErrOpenFailed
	}
	if _, _, splitOK := gcmsivOpenSplitBounds(int64(len(ciphertextAndTag))); !splitOK {
		return nil, wantTag, pqc.ErrMessageTooLarge
	}
	if _, aadOK := gcmsivCheckedByteLen(int64(len(aad))); !aadOK {
		return nil, wantTag, pqc.ErrMessageTooLarge
	}
	ctLen := len(ciphertextAndTag) - TagSize
	ct := ciphertextAndTag[:ctLen]
	if !gcmsivExtractTag16(&wantTag, ciphertextAndTag[ctLen:]) {
		return nil, wantTag, pqc.ErrOpenFailed
	}
	return ct, wantTag, nil
}

// Open decrypts and authenticates ciphertext || tag(16B) with RFC 8452 AES-256-GCM-SIV.
func (c *Cipher) Open(dst []byte, nonce *[NonceSize]byte, ciphertextAndTag, aad []byte) ([]byte, error) {
	ct, wantTag, err := prepareOpen(ciphertextAndTag, aad, len(c.key), len(nonce))
	if err != nil {
		return nil, err
	}
	ret, pt := sliceForAppend(dst, len(ct))
	if slicealias.InexactOverlap(pt, ciphertextAndTag) || slicealias.AnyOverlap(pt, aad) {
		return nil, pqc.ErrInvalidInput
	}
	var eq uint8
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
		eq = equal16(&gotTag, &wantTag)
		subtleext.ClearBytes(gotTag[:])
		subtleext.ClearBytes(wantTag[:])
		subtleext.ClearBytes(authKey[:])
		subtleext.Clear32(&encKey)
	})
	accept, zeroizePT := gcmsivOpenTagDecision(eq)
	if !accept {
		if zeroizePT {
			subtleext.ClearBytes(pt)
		}
		return nil, pqc.ErrOpenFailed
	}
	return ret, nil
}
