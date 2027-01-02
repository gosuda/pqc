// Package xaes256gcm implements C2SP XAES-256-GCM (extended 192-bit nonce AEAD
// built on NIST SP 800-108r1 CMAC-AES-256 subkey derivation and AES-256-GCM)
// over Go's standard library crypto/aes and crypto/cipher, plus a CMT-4 CTX
// committed variant via NewCTX.
package xaes256gcm

import (
	"crypto/aes"
	"crypto/cipher"
	"crypto/fips140"
	"math"
	"sync"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/ctxaead"
	"gosuda.org/pqc/internal/secretmem"
	"gosuda.org/pqc/internal/slicealias"
	"gosuda.org/pqc/internal/subtleext"
)

const (
	// KeySize is the XAES-256-GCM key size in bytes (256 bits).
	KeySize = 32
	// NonceSize is the XAES-256-GCM extended nonce size in bytes (192 bits).
	NonceSize = 24
	// TagSize is the raw XAES-256-GCM authentication tag size in bytes (128 bits).
	TagSize = 16
	// CTXTagSize is the wire tag size in bytes of CTX-committed XAES-256-GCM
	// (16-byte GCM tag followed by 32-byte SHA-512/256 commitment tag).
	CTXTagSize = ctxaead.WireTagSize

	gcmNonceSize = 12
)

var _ pqc.AEAD = (*xaesCipher)(nil)

// Security returns the security metadata for C2SP XAES-256-GCM (16-byte tag, non-CMT-4).
func Security() pqc.Security {
	return pqc.Security{
		Category:      pqc.Category5,
		IND:           pqc.INDCCA3,
		Reject:        pqc.RejectExplicit,
		ClassicalBits: 256,
		SymmetricBits: 256,
		CommitBits:    0,
		ConstantTime:  true,
		FIPS:          pqc.FIPSDelegated,
		Status:        pqc.StatusFinal,
		Assumptions:   pqc.AssumptionSymmetric,
		Attrs:         pqc.AttrINTCTXT | pqc.AttrINDDollar,
	}
}

// SecurityCTX returns the security metadata for CTX-committed XAES-256-GCM (48-byte tag, 128-bit CMT-4).
func SecurityCTX() pqc.Security {
	return pqc.Security{
		Category:      pqc.Category5,
		IND:           pqc.INDCCA3,
		Reject:        pqc.RejectExplicit,
		ClassicalBits: 256,
		SymmetricBits: 256,
		CommitBits:    128,
		ConstantTime:  true,
		FIPS:          pqc.FIPSDelegated,
		Status:        pqc.StatusFinal,
		Assumptions:   pqc.AssumptionSymmetric,
		Attrs:         pqc.AttrINTCTXT | pqc.AttrINDDollar | pqc.AttrCMT4,
	}
}

func newXAESCipher(key []byte) (*xaesCipher, error) {
	if len(key) != KeySize {
		return nil, pqc.ErrInvalidKey
	}
	if fips140.Enforced() {
		return nil, pqc.ErrUnsupportedSuite
	}
	block, err := aes.NewCipher(key)
	if err != nil {
		return nil, pqc.ErrInvalidKey
	}
	var k1 [aes.BlockSize]byte
	secretmem.Do(func() {
		var zero16 [aes.BlockSize]byte
		var l [aes.BlockSize]byte
		// Single-block CBC with zero IV evaluates AES_K(0^128) on the FIPS-approved path.
		cipher.NewCBCEncrypter(block, zero16[:]).CryptBlocks(l[:], zero16[:]) //nolint:gosec // NIST SP 800-38B CMAC L = AES_K(0^128)
		cmacDeriveK1(&k1, &l)
		subtleext.ClearBytes(l[:])
	})
	c := &xaesCipher{
		block: block,
		k1:    k1,
	}
	subtleext.ClearBytes(k1[:])
	return c, nil
}

// New constructs a pqc.AEAD for C2SP XAES-256-GCM with a 24-byte nonce and 16-byte tag.
// It delegates AES-256-CBC (for CMAC subkey derivation) and AES-256-GCM to Go's standard
// library without invoking raw single-block ECB encryption, keeping operations within
// Go's FIPS-approved path under GODEBUG=fips140=on.
func New(key []byte) (pqc.AEAD, error) {
	return newXAESCipher(key)
}

// NewCTX constructs a CMT-4 CTX-committed pqc.AEAD for XAES-256-GCM with a 24-byte
// nonce and a 48-byte wire tag (16-byte GCM tag || 32-byte SHA-512/256 commitment tag).
func NewCTX(key []byte) (pqc.AEAD, error) {
	inner, err := newXAESCipher(key)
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

type xaesCipher struct {
	mu sync.RWMutex
	// +checklocks:mu
	destroyed bool
	// +checklocks:mu
	block cipher.Block
	// +checklocks:mu
	k1 [aes.BlockSize]byte
}

func (x *xaesCipher) NonceSize() int { return NonceSize }

func (x *xaesCipher) Overhead() int { return TagSize }

func (x *xaesCipher) Security() pqc.Security { return Security() }

// Support reports the backend for a live cipher without performing an operation.
func (x *xaesCipher) Support(op pqc.Operation) pqc.OperationSupport {
	if op != pqc.OpSeal && op != pqc.OpOpen {
		return pqc.OperationSupport{Reason: pqc.ErrUnsupportedSuite}
	}
	if x == nil {
		return pqc.OperationSupport{Reason: pqc.ErrInvalidKey}
	}
	x.mu.RLock()
	defer x.mu.RUnlock()
	if x.destroyed {
		return pqc.OperationSupport{Reason: pqc.ErrKeyDestroyed}
	}
	return pqc.OperationSupport{Backend: pqc.BackendMixed, Allowed: true}
}

// cmacDeriveK1 derives the NIST SP 800-38B CMAC subkey K1 from L = AES_K(0^128)
// in constant time: K1 = (L << 1) ^ (0x87 if MSB(L) == 1 else 0).
//
//ct:strict
//go:noinline
func cmacDeriveK1(k1, l *[aes.BlockSize]byte) {
	msb := l[0] >> 7
	mask := uint8(0) - msb
	for i := range 15 { // ct:public-loop
		k1[i] = (l[i] << 1) | (l[i+1] >> 7)
	}
	k1[15] = (l[15] << 1) ^ (0x87 & mask)
}

// xaesPrepareKDFBlocks constructs M1 ^ K1 and M2 ^ K1 for C2SP XAES-256-GCM
// in constant time, where M1 = 0x00 || 0x01 || 'X' || 0x00 || N1 and
// M2 = 0x00 || 0x02 || 'X' || 0x00 || N1.
//
//ct:strict
//go:noinline
func xaesPrepareKDFBlocks(m1, m2, k1 *[aes.BlockSize]byte, n1 *[gcmNonceSize]byte) {
	m1[0] = 0x00 ^ k1[0]
	m1[1] = 0x01 ^ k1[1]
	m1[2] = 'X' ^ k1[2]
	m1[3] = 0x00 ^ k1[3]

	m2[0] = 0x00 ^ k1[0]
	m2[1] = 0x02 ^ k1[1]
	m2[2] = 'X' ^ k1[2]
	m2[3] = 0x00 ^ k1[3]

	for i := range 12 { // ct:public-loop
		b := n1[i]
		k := k1[4+i]
		m1[4+i] = b ^ k
		m2[4+i] = b ^ k
	}
}

func deriveSubKey(block cipher.Block, k1 *[aes.BlockSize]byte, kSub *[KeySize]byte, n1 *[gcmNonceSize]byte) {
	var m1, m2 [aes.BlockSize]byte
	var zero16 [aes.BlockSize]byte
	xaesPrepareKDFBlocks(&m1, &m2, k1, n1)
	// Use a fresh zero-IV CBC encrypter per single-block evaluation so CBC
	// chaining never corrupts the second 16 bytes of kSub.
	cipher.NewCBCEncrypter(block, zero16[:]).CryptBlocks(kSub[:aes.BlockSize], m1[:]) //nolint:gosec // C2SP XAES-256-GCM CMAC PRF block 1
	cipher.NewCBCEncrypter(block, zero16[:]).CryptBlocks(kSub[aes.BlockSize:], m2[:]) //nolint:gosec // C2SP XAES-256-GCM CMAC PRF block 2
	subtleext.ClearBytes(m1[:])
	subtleext.ClearBytes(m2[:])
}

func newSubGCM(block cipher.Block, k1 *[aes.BlockSize]byte, n1 *[gcmNonceSize]byte) (cipher.AEAD, error) {
	var kSub [KeySize]byte
	deriveSubKey(block, k1, &kSub, n1)
	subBlock, err := aes.NewCipher(kSub[:])
	subtleext.Clear32(&kSub)
	if err != nil {
		return nil, pqc.ErrInvalidKey
	}
	gcm, err := cipher.NewGCM(subBlock)
	if err != nil {
		return nil, pqc.ErrInvalidKey
	}
	return gcm, nil
}

// Seal implements cipher.AEAD. It panics if x is nil or destroyed, len(nonce) != NonceSize,
// or the inputs violate AES-GCM length or slice overlap rules.
//
// nopanic:allow-stdlib-aead-seal
func (x *xaesCipher) Seal(dst, nonce, plaintext, additionalData []byte) []byte {
	if x == nil {
		panic("xaes256gcm: nil cipher")
	}
	if len(nonce) != NonceSize {
		panic("xaes256gcm: incorrect nonce length")
	}
	x.mu.RLock()
	defer x.mu.RUnlock()
	if x.destroyed {
		panic(pqc.ErrKeyDestroyed)
	}
	if x.block == nil {
		panic(pqc.ErrInvalidKey)
	}
	if len(plaintext) > math.MaxInt-TagSize {
		panic(pqc.ErrMessageTooLarge)
	}
	ov := overlapInput{dst: dst, nonce: nonce, src: plaintext, aad: additionalData}
	if err := checkOverlap(ov, len(plaintext)+TagSize); err != nil {
		panic(err)
	}
	block := x.block
	k1 := x.k1
	var n1, n2 [gcmNonceSize]byte
	copy(n1[:], nonce[:gcmNonceSize])
	copy(n2[:], nonce[gcmNonceSize:])
	var out []byte
	var opErr error
	secretmem.Do(func() {
		gcm, err := newSubGCM(block, &k1, &n1)
		subtleext.ClearBytes(k1[:])
		subtleext.ClearBytes(n1[:])
		if err != nil {
			subtleext.ClearBytes(n2[:])
			opErr = err
			return
		}
		out = gcm.Seal(dst, n2[:], plaintext, additionalData)
		subtleext.ClearBytes(n2[:])
	})
	if opErr != nil {
		panic(opErr)
	}
	return out
}

func (x *xaesCipher) Open(dst, nonce, ciphertext, additionalData []byte) ([]byte, error) {
	if x == nil {
		return nil, pqc.ErrInvalidKey
	}
	if len(nonce) != NonceSize {
		return nil, pqc.ErrInvalidInput
	}
	x.mu.RLock()
	defer x.mu.RUnlock()
	if x.destroyed {
		return nil, pqc.ErrKeyDestroyed
	}
	if x.block == nil {
		return nil, pqc.ErrInvalidKey
	}
	if len(ciphertext) < TagSize {
		return nil, pqc.ErrOpenFailed
	}
	ptLen := len(ciphertext) - TagSize
	ov := overlapInput{dst: dst, nonce: nonce, src: ciphertext, aad: additionalData}
	if err := checkOverlap(ov, ptLen); err != nil {
		return nil, err
	}
	block := x.block
	k1 := x.k1
	var n1, n2 [gcmNonceSize]byte
	copy(n1[:], nonce[:gcmNonceSize])
	copy(n2[:], nonce[gcmNonceSize:])
	var out []byte
	var opErr error
	secretmem.Do(func() {
		gcm, err := newSubGCM(block, &k1, &n1)
		subtleext.ClearBytes(k1[:])
		subtleext.ClearBytes(n1[:])
		if err != nil {
			subtleext.ClearBytes(n2[:])
			opErr = pqc.ErrOpenFailed
			return
		}
		out, opErr = gcm.Open(dst, n2[:], ciphertext, additionalData)
		subtleext.ClearBytes(n2[:])
	})
	if opErr != nil {
		return nil, pqc.ErrOpenFailed
	}
	return out, nil
}

//go:noinline
func (x *xaesCipher) Destroy() {
	if x == nil {
		return
	}
	x.mu.Lock()
	defer x.mu.Unlock()
	if x.destroyed {
		return
	}
	subtleext.ClearBytes(x.k1[:])
	x.block = nil
	x.destroyed = true
}

type overlapInput struct {
	dst   []byte
	nonce []byte
	src   []byte
	aad   []byte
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

func checkOverlap(in overlapInput, outLen int) error {
	cand, ok := spareDstSlice(in.dst, outLen)
	if !ok {
		return nil
	}
	if slicealias.InexactOverlap(cand, in.src) ||
		slicealias.AnyOverlap(cand, in.nonce) ||
		slicealias.AnyOverlap(cand, in.aad) {
		return pqc.ErrInvalidInput
	}
	return nil
}
