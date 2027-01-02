// Package aesgcmsiv implements RFC 8452 AES-256-GCM-SIV with constant-time POLYVAL.
package aesgcmsiv

import (
	"crypto/aes"
	"crypto/cipher"
	"encoding/binary"
	"math"
	"runtime"
	"sync"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/ctxaead"
	"gosuda.org/pqc/internal/kernels"
	"gosuda.org/pqc/internal/secretmem"
	"gosuda.org/pqc/internal/slicealias"
	"gosuda.org/pqc/internal/subtleext"
)

var _ pqc.AEAD = (*aeadCipher)(nil)

// Security returns the security metadata for RFC 8452 AES-256-GCM-SIV (16-byte tag, non-CMT-4).
func Security() pqc.Security {
	return pqc.Security{
		Category:      pqc.Category5,
		IND:           pqc.INDCCA3,
		Reject:        pqc.RejectExplicit,
		ClassicalBits: 256,
		SymmetricBits: 256,
		CommitBits:    0,
		ConstantTime:  true,
		FIPS:          pqc.FIPSNone,
		Status:        pqc.StatusFinal,
		Assumptions:   pqc.AssumptionSymmetric,
		Attrs:         pqc.AttrINTCTXT | pqc.AttrMRAE,
	}
}

// SecurityCTX returns the security metadata for CTX-committed AES-256-GCM-SIV (48-byte tag, 128-bit CMT-4).
func SecurityCTX() pqc.Security {
	return pqc.Security{
		Category:      pqc.Category5,
		IND:           pqc.INDCCA3,
		Reject:        pqc.RejectExplicit,
		ClassicalBits: 256,
		SymmetricBits: 256,
		CommitBits:    128,
		ConstantTime:  true,
		FIPS:          pqc.FIPSNone,
		Status:        pqc.StatusFinal,
		Assumptions:   pqc.AssumptionSymmetric,
		Attrs:         pqc.AttrINTCTXT | pqc.AttrMRAE | pqc.AttrCMT4,
	}
}

// CTXTagSize is the wire tag size in bytes of CTX-committed AES-256-GCM-SIV
// (16-byte SIV tag followed by 32-byte SHA-512/256 commitment tag).
const CTXTagSize = ctxaead.WireTagSize

func newAeadCipher(key []byte) (*aeadCipher, error) {
	if len(key) != KeySize {
		return nil, pqc.ErrInvalidKey
	}
	var k [KeySize]byte
	copy(k[:], key)
	a := &aeadCipher{c: NewCipher(&k)}
	subtleext.Clear32(&k)
	return a, nil
}

// New constructs a pqc.AEAD for RFC 8452 AES-256-GCM-SIV with a 16-byte tag.
func New(key []byte) (pqc.AEAD, error) {
	return newAeadCipher(key)
}

// NewCTX constructs a CMT-4 CTX-committed pqc.AEAD for AES-256-GCM-SIV with a
// 48-byte wire tag (16-byte SIV tag || 32-byte SHA-512/256 commitment tag).
func NewCTX(key []byte) (pqc.AEAD, error) {
	inner, err := newAeadCipher(key)
	if err != nil {
		return nil, err
	}
	wrapped, err := ctxaead.New(inner, key, ctxDomain, SecurityCTX(), inner.Destroy)
	if err != nil {
		inner.Destroy()
		return nil, err
	}
	return wrapped, nil
}

type aeadCipher struct {
	mu sync.RWMutex
	// +checklocks:mu
	destroyed bool
	// +checklocks:mu
	c Cipher
}

func (a *aeadCipher) NonceSize() int { return NonceSize }

func (a *aeadCipher) Overhead() int { return TagSize }

func (a *aeadCipher) Security() pqc.Security { return Security() }

// Support reports the backend for a live cipher without performing an operation.
func (a *aeadCipher) Support(op pqc.Operation) pqc.OperationSupport {
	if op != pqc.OpSeal && op != pqc.OpOpen {
		return pqc.OperationSupport{Reason: pqc.ErrUnsupportedSuite}
	}
	if a == nil {
		return pqc.OperationSupport{Reason: pqc.ErrInvalidKey}
	}
	a.mu.RLock()
	defer a.mu.RUnlock()
	if a.destroyed {
		return pqc.OperationSupport{Reason: pqc.ErrKeyDestroyed}
	}
	return pqc.OperationSupport{Backend: pqc.BackendMixed, Allowed: true}
}

// Seal implements cipher.AEAD. It panics if a is nil or destroyed, len(nonce) != NonceSize,
// or the inputs violate RFC 8452 length or overlap rules.
//
// nopanic:allow-stdlib-aead-seal
func (a *aeadCipher) Seal(dst, nonce, plaintext, additionalData []byte) []byte {
	if a == nil {
		panic("aesgcmsiv: nil cipher")
	}
	if len(nonce) != NonceSize {
		panic("aesgcmsiv: incorrect nonce length")
	}
	a.mu.RLock()
	defer a.mu.RUnlock()
	if a.destroyed {
		panic(pqc.ErrKeyDestroyed)
	}
	if len(plaintext) <= math.MaxInt-TagSize {
		if cand, ok := spareDstSlice(dst, len(plaintext)+TagSize); ok && slicealias.AnyOverlap(cand, nonce) {
			panic(pqc.ErrInvalidInput)
		}
	}
	var n [NonceSize]byte
	copy(n[:], nonce)
	out, err := a.c.Seal(dst, &n, plaintext, additionalData)
	subtleext.ClearBytes(n[:])
	if err != nil {
		panic(err)
	}
	return out
}

func (a *aeadCipher) Open(dst, nonce, ciphertext, additionalData []byte) ([]byte, error) {
	if a == nil {
		return nil, pqc.ErrInvalidKey
	}
	if len(nonce) != NonceSize {
		return nil, pqc.ErrInvalidInput
	}
	a.mu.RLock()
	defer a.mu.RUnlock()
	if a.destroyed {
		return nil, pqc.ErrKeyDestroyed
	}
	if len(ciphertext) >= TagSize {
		if cand, ok := spareDstSlice(dst, len(ciphertext)-TagSize); ok && slicealias.AnyOverlap(cand, nonce) {
			return nil, pqc.ErrInvalidInput
		}
	}
	var n [NonceSize]byte
	copy(n[:], nonce)
	out, err := a.c.Open(dst, &n, ciphertext, additionalData)
	subtleext.ClearBytes(n[:])
	return out, err
}

func spareDstSlice(dst []byte, n int) ([]byte, bool) {
	if n <= 0 {
		return nil, false
	}
	base := len(dst)
	if cap(dst) < base || cap(dst)-base < n {
		return nil, false
	}
	end := base + n
	if end < base || end > cap(dst) {
		return nil, false
	}
	return dst[base:end], true
}

//go:noinline
func (a *aeadCipher) Destroy() {
	if a == nil {
		return
	}
	a.mu.Lock()
	defer a.mu.Unlock()
	if a.destroyed {
		return
	}
	a.c.Clear()
	a.destroyed = true
}

const (
	cipherUninit  uint8 = 0
	cipherActive  uint8 = 1
	cipherCleared uint8 = 2
)

// Cipher holds an AES-256-GCM-SIV key on the stack.
type Cipher struct {
	key   [KeySize]byte
	state uint8
}

// NewCipher constructs a stack-allocatable AES-256-GCM-SIV Cipher from key.
// Passing a nil key returns an uninitialized Cipher that fails closed with pqc.ErrInvalidKey.
func NewCipher(key *[KeySize]byte) Cipher {
	if key == nil {
		return Cipher{}
	}
	return Cipher{key: *key, state: cipherActive}
}

// Clear wipes key material from c.
//
//go:noinline
func (c *Cipher) Clear() {
	if c == nil {
		return
	}
	clear(c.key[:])
	c.state = cipherCleared
	runtime.KeepAlive(c)
}

func (c *Cipher) checkActive() error {
	if c == nil {
		return pqc.ErrInvalidKey
	}
	switch c.state {
	case cipherActive:
		return nil
	case cipherCleared:
		return pqc.ErrKeyDestroyed
	default:
		return pqc.ErrInvalidKey
	}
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

func (p *polyvalState) updatePadded(data []byte) error {
	plan, ok := gcmsivComputeBlockPlan(int64(len(data)))
	if !ok {
		return pqc.ErrMessageTooLarge
	}
	var blk [gcmsivBlockSize]byte
	for b := int64(0); b < plan.fullBlocks; b++ {
		if len(data) < gcmsivBlockSize {
			subtleext.ClearBytes(blk[:])
			return pqc.ErrInvalidInput
		}
		if !gcmsivCopyFullBlock(&blk, data) {
			subtleext.ClearBytes(blk[:])
			return pqc.ErrInvalidInput
		}
		p.updateBlock(&blk)
		data = data[gcmsivBlockSize:]
	}
	if plan.remBytes > 0 {
		if !gcmsivPadLastBlock(&blk, data) {
			subtleext.ClearBytes(blk[:])
			return pqc.ErrInvalidInput
		}
		p.updateBlock(&blk)
	}
	subtleext.ClearBytes(blk[:])
	return nil
}

//go:noinline
func (p *polyvalState) clear() {
	subtleext.ClearBytes(p.h[:])
	subtleext.ClearBytes(p.s[:])
}

func deriveSubKeys(base cipher.Block, nonce *[NonceSize]byte, authKey *[16]byte, encKey *[32]byte) error {
	if base == nil || nonce == nil || authKey == nil || encKey == nil {
		return pqc.ErrInvalidInput
	}
	var inBlk, outBlk [gcmsivBlockSize]byte
	var raw [gcmsivSubKeyBytes]byte
	for i := range gcmsivSubKeyBlocks {
		if !gcmsivInitKDFBlock(&inBlk, nonce, i) {
			subtleext.ClearBytes(raw[:])
			subtleext.ClearBytes(inBlk[:])
			subtleext.ClearBytes(outBlk[:])
			return pqc.ErrInvalidInput
		}
		base.Encrypt(outBlk[:], inBlk[:])
		if !gcmsivCopyKDFHalf(&raw, &outBlk, i) {
			subtleext.ClearBytes(raw[:])
			subtleext.ClearBytes(inBlk[:])
			subtleext.ClearBytes(outBlk[:])
			return pqc.ErrInvalidInput
		}
	}
	gcmsivSplitDerivedKeys(&raw, authKey, encKey)
	subtleext.ClearBytes(raw[:])
	subtleext.ClearBytes(inBlk[:])
	subtleext.ClearBytes(outBlk[:])
	return nil
}

type tagInputs struct {
	authKey   *[16]byte
	nonce     *[NonceSize]byte
	aad       []byte
	plaintext []byte
}

func computeTag(encBlock cipher.Block, in tagInputs) ([TagSize]byte, error) {
	if encBlock == nil || in.authKey == nil || in.nonce == nil {
		return [TagSize]byte{}, pqc.ErrInvalidInput
	}
	pv := polyvalState{h: *in.authKey}
	if err := pv.updatePadded(in.aad); err != nil {
		pv.clear()
		return [TagSize]byte{}, err
	}
	if err := pv.updatePadded(in.plaintext); err != nil {
		pv.clear()
		return [TagSize]byte{}, err
	}

	var lenBlk [gcmsivBlockSize]byte
	if !gcmsivEncodeLengthBlock(&lenBlk, int64(len(in.aad)), int64(len(in.plaintext))) {
		pv.clear()
		subtleext.ClearBytes(lenBlk[:])
		return [TagSize]byte{}, pqc.ErrMessageTooLarge
	}
	pv.updateBlock(&lenBlk)

	var s [gcmsivBlockSize]byte
	gcmsivMaskTagPreimage(&s, &pv.s, in.nonce)

	var tag [TagSize]byte
	encBlock.Encrypt(tag[:], s[:])
	pv.clear()
	subtleext.ClearBytes(lenBlk[:])
	subtleext.ClearBytes(s[:])
	return tag, nil
}

func ctrXORTail(encBlock cipher.Block, ctr *[gcmsivBlockSize]byte, dst, src []byte) error {
	var blk [gcmsivBlockSize]byte
	if !gcmsivPadLastBlock(&blk, src) {
		subtleext.ClearBytes(blk[:])
		return pqc.ErrInvalidInput
	}
	var ks [gcmsivBlockSize]byte
	encBlock.Encrypt(ks[:], ctr[:])
	xorBlock16(&blk, &ks)
	if !gcmsivWriteBlock(dst, &blk, len(src)) {
		subtleext.ClearBytes(blk[:])
		subtleext.ClearBytes(ks[:])
		return pqc.ErrShortBuffer
	}
	subtleext.ClearBytes(blk[:])
	subtleext.ClearBytes(ks[:])
	return nil
}

func ctrXORFullBlock(encBlock cipher.Block, ctr *[gcmsivBlockSize]byte, dst, src []byte) error {
	var blk, ks [gcmsivBlockSize]byte
	if !gcmsivCopyFullBlock(&blk, src) {
		subtleext.ClearBytes(blk[:])
		return pqc.ErrInvalidInput
	}
	encBlock.Encrypt(ks[:], ctr[:])
	xorBlock16(&blk, &ks)
	if !gcmsivWriteBlock(dst, &blk, gcmsivBlockSize) {
		subtleext.ClearBytes(blk[:])
		subtleext.ClearBytes(ks[:])
		return pqc.ErrShortBuffer
	}
	incCounterLE32(ctr)
	subtleext.ClearBytes(blk[:])
	subtleext.ClearBytes(ks[:])
	return nil
}

func ctrXOR(encBlock cipher.Block, tag *[TagSize]byte, dst, src []byte) error {
	if len(dst) != len(src) {
		return pqc.ErrShortBuffer
	}
	plan, ok := gcmsivComputeBlockPlan(int64(len(src)))
	if !ok {
		return pqc.ErrMessageTooLarge
	}
	var ctr [gcmsivBlockSize]byte
	gcmsivInitCounterBlock(&ctr, tag)
	defer subtleext.ClearBytes(ctr[:])

	for b := int64(0); b < plan.fullBlocks; b++ {
		if len(dst) < gcmsivBlockSize {
			return pqc.ErrShortBuffer
		}
		if len(src) < gcmsivBlockSize {
			return pqc.ErrInvalidInput
		}
		if err := ctrXORFullBlock(encBlock, &ctr, dst, src); err != nil {
			return err
		}
		dst = dst[gcmsivBlockSize:]
		src = src[gcmsivBlockSize:]
	}
	if plan.remBytes > 0 {
		return ctrXORTail(encBlock, &ctr, dst, src)
	}
	return nil
}

func incCounterLE32(ctr *[16]byte) {
	gcmsivIncCounterLE32(ctr)
}

func checkLength(n int) error {
	if _, ok := gcmsivCheckedByteLen(int64(n)); !ok {
		return pqc.ErrMessageTooLarge
	}
	return nil
}

func sliceForAppend(in []byte, n int) (head, tail []byte, err error) {
	base := len(in)
	total, ok := gcmsivCheckedAddLen(base, n, math.MaxInt)
	if !ok || total < 0 {
		return nil, nil, pqc.ErrMessageTooLarge
	}
	if cap(in) >= total {
		head = in[:total]
	} else {
		head = make([]byte, total)
		copy(head, in)
	}
	if base > len(head) {
		return nil, nil, pqc.ErrInvalidInput
	}
	return head, head[base:], nil
}

func hasSealOverlap(out, plaintext []byte, nonce *[NonceSize]byte, aad []byte) bool {
	return slicealias.InexactOverlap(out, plaintext) || slicealias.AnyOverlap(out, nonce[:]) || slicealias.AnyOverlap(out, aad)
}

func (c *Cipher) prepareSeal(dst []byte, nonce *[NonceSize]byte, plaintext, aad []byte) (ret, ctOut, tagOut []byte, err error) {
	if !validGCMSIVParams(len(c.key), NonceSize, TagSize) {
		return nil, nil, nil, pqc.ErrInvalidKey
	}
	if err := checkLength(len(aad)); err != nil {
		return nil, nil, nil, err
	}
	if err := checkLength(len(plaintext)); err != nil {
		return nil, nil, nil, err
	}
	ptLen := len(plaintext)
	totalOut, okOut := gcmsivCheckedAddLen(ptLen, TagSize, math.MaxInt)
	if !okOut {
		return nil, nil, nil, pqc.ErrMessageTooLarge
	}
	ret, out, err := sliceForAppend(dst, totalOut)
	if err != nil {
		return nil, nil, nil, err
	}
	if hasSealOverlap(out, plaintext, nonce, aad) {
		return nil, nil, nil, pqc.ErrInvalidInput
	}
	if ptLen > len(out) {
		return nil, nil, nil, pqc.ErrShortBuffer
	}
	return ret, out[:ptLen], out[ptLen:], nil
}

type derivedKeySealOp struct {
	key       *[KeySize]byte
	nonce     *[NonceSize]byte
	ctOut     []byte
	tagOut    []byte
	plaintext []byte
	aad       []byte
}

func sealWithDerivedKeys(op derivedKeySealOp) error {
	base, err := aes.NewCipher(op.key[:])
	if err != nil {
		return pqc.ErrInvalidKey
	}
	var authKey [16]byte
	var encKey [32]byte
	defer subtleext.ClearBytes(authKey[:])
	defer subtleext.Clear32(&encKey)
	if err := deriveSubKeys(base, op.nonce, &authKey, &encKey); err != nil {
		return err
	}
	encBlock, err := aes.NewCipher(encKey[:])
	if err != nil {
		return pqc.ErrInvalidKey
	}
	tag, err := computeTag(encBlock, tagInputs{authKey: &authKey, nonce: op.nonce, aad: op.aad, plaintext: op.plaintext})
	if err != nil {
		return err
	}
	defer subtleext.ClearBytes(tag[:])
	if err := ctrXOR(encBlock, &tag, op.ctOut, op.plaintext); err != nil {
		return err
	}
	copy(op.tagOut, tag[:])
	return nil
}

// Seal encrypts and authenticates plaintext with RFC 8452 AES-256-GCM-SIV,
// appending ciphertext || tag(16B) to dst.
func (c *Cipher) Seal(dst []byte, nonce *[NonceSize]byte, plaintext, aad []byte) ([]byte, error) {
	if err := c.checkActive(); err != nil {
		return nil, err
	}
	if nonce == nil {
		return nil, pqc.ErrInvalidInput
	}
	ret, ctOut, tagOut, err := c.prepareSeal(dst, nonce, plaintext, aad)
	if err != nil {
		return nil, err
	}
	var opErr error
	secretmem.Do(func() {
		opErr = sealWithDerivedKeys(derivedKeySealOp{
			key: &c.key, nonce: nonce, ctOut: ctOut, tagOut: tagOut, plaintext: plaintext, aad: aad,
		})
	})
	if opErr != nil {
		subtleext.ClearBytes(ctOut)
		subtleext.ClearBytes(tagOut)
		return nil, opErr
	}
	return ret, nil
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

type derivedKeyOpenOp struct {
	key     *[KeySize]byte
	nonce   *[NonceSize]byte
	wantTag *[TagSize]byte
	pt      []byte
	ct      []byte
	aad     []byte
}

func openWithDerivedKeys(op derivedKeyOpenOp) (uint8, error) {
	base, err := aes.NewCipher(op.key[:])
	if err != nil {
		return 0, pqc.ErrInvalidKey
	}
	var authKey [16]byte
	var encKey [32]byte
	defer subtleext.ClearBytes(authKey[:])
	defer subtleext.Clear32(&encKey)
	if err := deriveSubKeys(base, op.nonce, &authKey, &encKey); err != nil {
		return 0, err
	}
	encBlock, err := aes.NewCipher(encKey[:])
	if err != nil {
		return 0, pqc.ErrInvalidKey
	}
	if err := ctrXOR(encBlock, op.wantTag, op.pt, op.ct); err != nil {
		return 0, err
	}
	gotTag, err := computeTag(encBlock, tagInputs{authKey: &authKey, nonce: op.nonce, aad: op.aad, plaintext: op.pt})
	if err != nil {
		return 0, err
	}
	eq := equal16(&gotTag, op.wantTag)
	subtleext.ClearBytes(gotTag[:])
	return eq, nil
}

func finishOpenDecision(ret, pt []byte, eq uint8, opErr error) ([]byte, error) {
	if opErr != nil {
		subtleext.ClearBytes(pt)
		return nil, opErr
	}
	accept, zeroizePT := gcmsivOpenTagDecision(eq)
	if !accept {
		if zeroizePT {
			subtleext.ClearBytes(pt)
		}
		return nil, pqc.ErrOpenFailed
	}
	return ret, nil
}

// Open decrypts and authenticates ciphertext || tag(16B) with RFC 8452 AES-256-GCM-SIV.
func (c *Cipher) Open(dst []byte, nonce *[NonceSize]byte, ciphertextAndTag, aad []byte) ([]byte, error) {
	if err := c.checkActive(); err != nil {
		return nil, err
	}
	if nonce == nil {
		return nil, pqc.ErrInvalidInput
	}
	ct, wantTag, err := prepareOpen(ciphertextAndTag, aad, len(c.key), len(nonce))
	if err != nil {
		return nil, err
	}
	defer subtleext.ClearBytes(wantTag[:])
	ret, pt, err := sliceForAppend(dst, len(ct))
	if err != nil {
		return nil, err
	}
	if slicealias.InexactOverlap(pt, ciphertextAndTag) || slicealias.AnyOverlap(pt, nonce[:]) || slicealias.AnyOverlap(pt, aad) {
		return nil, pqc.ErrInvalidInput
	}
	var eq uint8
	var opErr error
	secretmem.Do(func() {
		eq, opErr = openWithDerivedKeys(derivedKeyOpenOp{
			key: &c.key, nonce: nonce, wantTag: &wantTag, pt: pt, ct: ct, aad: aad,
		})
	})
	return finishOpenDecision(ret, pt, eq, opErr)
}
