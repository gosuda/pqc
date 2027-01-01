// Package aegis256 implements RFC 10032 AEGIS-256 (256-bit tag) and its CMT-4
// AD-prehashed variant AEGIS-256-CMT in constant time.
package aegis256

import (
	"encoding/binary"
	"math"
	"runtime"
	"sync"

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

	_ pqc.AEAD = (*aeadCipher)(nil)
)

// Security returns the security metadata for RFC 10032 AEGIS-256 (256-bit tag, non-CMT-4).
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
		Attrs:         pqc.AttrINTCTXT | pqc.AttrINDDollar,
	}
}

// SecurityCMT returns the security metadata for AEGIS-256-CMT (AD-prehashed 128-bit CMT-4).
func SecurityCMT() pqc.Security {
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
		Attrs:         pqc.AttrINTCTXT | pqc.AttrINDDollar | pqc.AttrCMT4,
	}
}

// New constructs a pqc.AEAD for RFC 10032 AEGIS-256 with a 256-bit authentication tag.
// Raw AEGIS-256 is not CMT-4 against an adversary choosing associated data; use NewCMT
// when key and context commitment are required.
func New(key []byte) (pqc.AEAD, error) {
	return newAEADCipher(key, false)
}

// NewCMT constructs a pqc.AEAD for AEGIS-256-CMT, pre-hashing associated data with
// SHA3-512 to provide 128-bit CMT-4 key and context commitment.
func NewCMT(key []byte) (pqc.AEAD, error) {
	return newAEADCipher(key, true)
}

func newAEADCipher(key []byte, cmt bool) (pqc.AEAD, error) {
	if len(key) != KeySize {
		return nil, pqc.ErrInvalidKey
	}
	var k [KeySize]byte
	copy(k[:], key)
	a := &aeadCipher{
		c:   NewCipher(&k),
		cmt: cmt,
	}
	subtleext.Clear32(&k)
	return a, nil
}

type aeadCipher struct {
	mu sync.RWMutex
	// +checklocks:mu
	destroyed bool
	// +checklocks:mu
	c   Cipher
	cmt bool
}

func (a *aeadCipher) NonceSize() int { return NonceSize }

func (a *aeadCipher) Overhead() int { return TagSize256 }

func (a *aeadCipher) Security() pqc.Security {
	if a != nil && a.cmt {
		return SecurityCMT()
	}
	return Security()
}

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
	return pqc.OperationSupport{Backend: pqc.BackendLocal, Allowed: true}
}

// Seal implements cipher.AEAD. It panics if a is nil or destroyed, len(nonce) != NonceSize,
// or the inputs violate RFC 10032 length or overlap rules.
//
// nopanic:allow-stdlib-aead-seal
func (a *aeadCipher) Seal(dst, nonce, plaintext, additionalData []byte) []byte {
	if a == nil {
		panic("aegis256: nil cipher")
	}
	if len(nonce) != NonceSize {
		panic("aegis256: incorrect nonce length")
	}
	a.mu.RLock()
	defer a.mu.RUnlock()
	if a.destroyed {
		panic(pqc.ErrKeyDestroyed)
	}
	var n [NonceSize]byte
	copy(n[:], nonce)
	var out []byte
	var err error
	if a.cmt {
		out, err = a.c.SealCMT(dst, &n, plaintext, additionalData)
	} else {
		out, err = a.c.SealRaw256(dst, &n, plaintext, additionalData)
	}
	subtleext.Clear32(&n)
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
	var n [NonceSize]byte
	copy(n[:], nonce)
	var out []byte
	var err error
	if a.cmt {
		out, err = a.c.OpenCMT(dst, &n, ciphertext, additionalData)
	} else {
		out, err = a.c.OpenRaw256(dst, &n, ciphertext, additionalData)
	}
	subtleext.Clear32(&n)
	return out, err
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

// Cipher holds a 256-bit AEGIS-256 key on the stack for zero-allocation Seal/Open calls.
type Cipher struct {
	key   [KeySize]byte
	state uint8
}

// NewCipher constructs a stack-allocatable AEGIS-256 Cipher from key.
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
	clearBlock16(&t)
	clearBlock16(&t0)
	clearBlock16(&t1)
	return tag
}

func (s *state) absorbAD(ad []byte) error {
	plan, ok := aegisComputeBlockPlan(int64(len(ad)))
	if !ok {
		return pqc.ErrMessageTooLarge
	}
	var blk [aegisBlockSize]byte
	for b := int64(0); b < plan.fullBlocks; b++ {
		if len(ad) < aegisBlockSize {
			subtleext.ClearBytes(blk[:])
			return pqc.ErrInvalidInput
		}
		if !aegisCopyFullBlock(&blk, ad) {
			subtleext.ClearBytes(blk[:])
			return pqc.ErrInvalidInput
		}
		s.update(blk)
		ad = ad[aegisBlockSize:]
	}
	if plan.remBytes > 0 {
		if !aegisPadLastBlock(&blk, ad) {
			subtleext.ClearBytes(blk[:])
			return pqc.ErrInvalidInput
		}
		s.update(blk)
	}
	subtleext.ClearBytes(blk[:])
	return nil
}

func (s *state) encFullBlock(dst, plaintext []byte, xi *[aegisBlockSize]byte) error {
	if !aegisCopyFullBlock(xi, plaintext) {
		return pqc.ErrInvalidInput
	}
	z := s.keystream()
	ci := xor16(*xi, z)
	if !aegisWriteBlock(dst, &ci, aegisBlockSize) {
		return pqc.ErrShortBuffer
	}
	s.update(*xi)
	return nil
}

func (s *state) encTailBlock(dst, plaintext []byte, xi *[aegisBlockSize]byte) error {
	if !aegisPadLastBlock(xi, plaintext) {
		return pqc.ErrInvalidInput
	}
	z := s.keystream()
	ci := xor16(*xi, z)
	if !aegisWriteBlock(dst, &ci, len(plaintext)) {
		return pqc.ErrShortBuffer
	}
	s.update(*xi)
	return nil
}

func (s *state) encBlocks(dst, plaintext []byte) error {
	if len(dst) != len(plaintext) {
		return pqc.ErrShortBuffer
	}
	plan, ok := aegisComputeBlockPlan(int64(len(plaintext)))
	if !ok {
		return pqc.ErrMessageTooLarge
	}
	var xi [aegisBlockSize]byte
	for b := int64(0); b < plan.fullBlocks; b++ {
		if len(dst) < aegisBlockSize {
			subtleext.ClearBytes(xi[:])
			return pqc.ErrShortBuffer
		}
		if len(plaintext) < aegisBlockSize {
			subtleext.ClearBytes(xi[:])
			return pqc.ErrInvalidInput
		}
		if err := s.encFullBlock(dst, plaintext, &xi); err != nil {
			subtleext.ClearBytes(xi[:])
			return err
		}
		dst = dst[aegisBlockSize:]
		plaintext = plaintext[aegisBlockSize:]
	}
	if plan.remBytes > 0 {
		if err := s.encTailBlock(dst, plaintext, &xi); err != nil {
			subtleext.ClearBytes(xi[:])
			return err
		}
	}
	subtleext.ClearBytes(xi[:])
	return nil
}

func (s *state) decFullBlock(dst, ciphertext []byte, ci, xi *[aegisBlockSize]byte) error {
	if !aegisCopyFullBlock(ci, ciphertext) {
		return pqc.ErrInvalidInput
	}
	z := s.keystream()
	*xi = xor16(*ci, z)
	if !aegisWriteBlock(dst, xi, aegisBlockSize) {
		return pqc.ErrShortBuffer
	}
	s.update(*xi)
	return nil
}

func (s *state) decTailBlock(dst, ciphertext []byte, ci, xi *[aegisBlockSize]byte) error {
	rem := len(ciphertext)
	if !aegisPadLastBlock(ci, ciphertext) {
		return pqc.ErrInvalidInput
	}
	z := s.keystream()
	*xi = xor16(*ci, z)
	if !aegisWriteBlock(dst, xi, rem) || !aegisZeroPadTail(xi, rem) {
		return pqc.ErrShortBuffer
	}
	s.update(*xi)
	return nil
}

func (s *state) decBlocks(dst, ciphertext []byte) error {
	if len(dst) != len(ciphertext) {
		return pqc.ErrShortBuffer
	}
	plan, ok := aegisComputeBlockPlan(int64(len(ciphertext)))
	if !ok {
		return pqc.ErrMessageTooLarge
	}
	var ci, xi [aegisBlockSize]byte
	for b := int64(0); b < plan.fullBlocks; b++ {
		if len(dst) < aegisBlockSize {
			subtleext.ClearBytes(ci[:])
			subtleext.ClearBytes(xi[:])
			return pqc.ErrShortBuffer
		}
		if len(ciphertext) < aegisBlockSize {
			subtleext.ClearBytes(ci[:])
			subtleext.ClearBytes(xi[:])
			return pqc.ErrInvalidInput
		}
		if err := s.decFullBlock(dst, ciphertext, &ci, &xi); err != nil {
			subtleext.ClearBytes(ci[:])
			subtleext.ClearBytes(xi[:])
			return err
		}
		dst = dst[aegisBlockSize:]
		ciphertext = ciphertext[aegisBlockSize:]
	}
	if plan.remBytes > 0 {
		if err := s.decTailBlock(dst, ciphertext, &ci, &xi); err != nil {
			subtleext.ClearBytes(ci[:])
			subtleext.ClearBytes(xi[:])
			return err
		}
	}
	subtleext.ClearBytes(ci[:])
	subtleext.ClearBytes(xi[:])
	return nil
}

func inexactOverlap(x, y []byte) bool {
	return slicealias.InexactOverlap(x, y)
}

func sliceForAppend(in []byte, n int) (head, tail []byte, err error) {
	base := len(in)
	total, ok := aegisCheckedAddLen(base, n, math.MaxInt)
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

type sealBuffers struct {
	ret    []byte
	out    []byte
	ptOut  []byte
	tagOut []byte
}

func prepareSealBuffers(dst, plaintext []byte, tagSize int) (sealBuffers, error) {
	ptLen := len(plaintext)
	totalOut, ok := aegisCheckedAddLen(ptLen, tagSize, math.MaxInt)
	if !ok {
		return sealBuffers{}, pqc.ErrMessageTooLarge
	}
	ret, out, err := sliceForAppend(dst, totalOut)
	if err != nil {
		return sealBuffers{}, err
	}
	if inexactOverlap(out, plaintext) {
		return sealBuffers{}, pqc.ErrInvalidInput
	}
	if ptLen > len(out) {
		return sealBuffers{}, pqc.ErrShortBuffer
	}
	return sealBuffers{ret: ret, out: out, ptOut: out[:ptLen], tagOut: out[ptLen:]}, nil
}

// SealRaw256 encrypts plaintext and authenticates ad using RFC 10032 AEGIS-256 with a 256-bit tag.
func (c *Cipher) SealRaw256(dst []byte, nonce *[NonceSize]byte, plaintext, ad []byte) ([]byte, error) {
	if err := c.checkActive(); err != nil {
		return nil, err
	}
	if nonce == nil {
		return nil, pqc.ErrInvalidInput
	}
	plan, ok := aegisPrepareAEADPlan(aegisPlanRequest{
		keyLen:   KeySize,
		nonceLen: NonceSize,
		tagSize:  TagSize256,
		adLen:    int64(len(ad)),
		msgLen:   int64(len(plaintext)),
	})
	if !ok {
		return nil, pqc.ErrMessageTooLarge
	}
	bufs, err := prepareSealBuffers(dst, plaintext, int(plan.tagSize))
	if err != nil {
		return nil, err
	}
	if slicealias.AnyOverlap(bufs.out, nonce[:]) || slicealias.AnyOverlap(bufs.out, ad) {
		return nil, pqc.ErrInvalidInput
	}
	var opErr error
	secretmem.Do(func() {
		var s state
		s.init(&c.key, nonce)
		if err := s.absorbAD(ad); err != nil {
			opErr = err
			s.clear()
			return
		}
		if err := s.encBlocks(bufs.ptOut, plaintext); err != nil {
			opErr = err
			s.clear()
			return
		}
		tag := s.finalize256(plan.adBits, plan.msgBits)
		copy(bufs.tagOut, tag[:])
		subtleext.Clear32(&tag)
		s.clear()
	})
	if opErr != nil {
		subtleext.ClearBytes(bufs.ptOut)
		subtleext.ClearBytes(bufs.tagOut)
		return nil, opErr
	}
	return bufs.ret, nil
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

func hasOpenOverlap(pt, ciphertextAndTag []byte, nonce *[NonceSize]byte, ad []byte) bool {
	return inexactOverlap(pt, ciphertextAndTag) || slicealias.AnyOverlap(pt, nonce[:]) || slicealias.AnyOverlap(pt, ad)
}

//ct:strict
//go:noinline
func aegisEqualTag256(got, want *[TagSize256]byte) uint8 {
	return subtleext.Equal32(got, want)
}

func finishOpen256(ret, pt []byte, eq uint8, opErr error) ([]byte, error) {
	if opErr != nil {
		subtleext.ClearBytes(pt)
		return nil, opErr
	}
	accept, zeroizePT := aegisOpenTagDecision(eq)
	if !accept {
		if zeroizePT {
			subtleext.ClearBytes(pt)
		}
		return nil, pqc.ErrOpenFailed
	}
	return ret, nil
}

// OpenRaw256 decrypts ciphertext || tag(32B) using RFC 10032 AEGIS-256 with a 256-bit tag.
func (c *Cipher) OpenRaw256(dst []byte, nonce *[NonceSize]byte, ciphertextAndTag, ad []byte) ([]byte, error) {
	if err := c.checkActive(); err != nil {
		return nil, err
	}
	if nonce == nil {
		return nil, pqc.ErrInvalidInput
	}
	plan, ct, wantTag, err := prepareOpen256(ciphertextAndTag, ad)
	if err != nil {
		return nil, err
	}
	ret, pt, err := sliceForAppend(dst, len(ct))
	if err != nil {
		subtleext.Clear32(&wantTag)
		return nil, err
	}
	if hasOpenOverlap(pt, ciphertextAndTag, nonce, ad) {
		subtleext.Clear32(&wantTag)
		return nil, pqc.ErrInvalidInput
	}
	var eq uint8
	var opErr error
	secretmem.Do(func() {
		var s state
		s.init(&c.key, nonce)
		if err := s.absorbAD(ad); err != nil {
			opErr = err
			subtleext.Clear32(&wantTag)
			s.clear()
			return
		}
		if err := s.decBlocks(pt, ct); err != nil {
			opErr = err
			subtleext.Clear32(&wantTag)
			s.clear()
			return
		}
		gotTag := s.finalize256(plan.adBits, plan.msgBits)
		eq = aegisEqualTag256(&gotTag, &wantTag)
		subtleext.Clear32(&gotTag)
		subtleext.Clear32(&wantTag)
		s.clear()
	})
	return finishOpen256(ret, pt, eq, opErr)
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
func (c *Cipher) SealCMT(dst []byte, nonce *[NonceSize]byte, plaintext, ad []byte) ([]byte, error) {
	if err := c.checkActive(); err != nil {
		return nil, err
	}
	if nonce == nil {
		return nil, pqc.ErrInvalidInput
	}
	digest := hashADForCMT(ad)
	ret, err := c.SealRaw256(dst, nonce, plaintext, digest[:])
	subtleext.ClearBytes(digest[:])
	return ret, err
}

// OpenCMT decrypts and verifies an AEGIS-256-CMT ciphertext || tag(32B).
func (c *Cipher) OpenCMT(dst []byte, nonce *[NonceSize]byte, ciphertextAndTag, ad []byte) ([]byte, error) {
	if err := c.checkActive(); err != nil {
		return nil, err
	}
	if nonce == nil {
		return nil, pqc.ErrInvalidInput
	}
	digest := hashADForCMT(ad)
	ret, err := c.OpenRaw256(dst, nonce, ciphertextAndTag, digest[:])
	subtleext.ClearBytes(digest[:])
	return ret, err
}
