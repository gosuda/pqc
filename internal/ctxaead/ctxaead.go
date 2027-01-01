// Package ctxaead implements the shared SHA-512/256 CMT-4 CTX commitment tag
// wrapper used by XAES-256-GCM-CTX, AES-256-GCM-SIV-CTX, boxaead, and cascade.
package ctxaead

import (
	"crypto/cipher"
	"crypto/sha512"
	"encoding/binary"
	"errors"
	"io"
	"math"
	"sync"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/secretmem"
	"gosuda.org/pqc/internal/slicealias"
	"gosuda.org/pqc/internal/subtleext"
)

const (
	// KeySize is the required symmetric key size in bytes.
	KeySize = 32
	// OrigTagSize is the required inner AEAD authentication tag size in bytes.
	OrigTagSize = 16
	// CTXTagSize is the SHA-512/256 commitment tag size in bytes.
	CTXTagSize = 32
	// WireTagSize is the total wire tag size in bytes (origTag || T_ctx).
	WireTagSize = OrigTagSize + CTXTagSize
	// MaxDomainLen is the maximum supported domain separator length in bytes.
	MaxDomainLen = math.MaxUint16
	// MaxNonceLen is the maximum supported nonce length in bytes.
	MaxNonceLen = math.MaxUint16
)

var _ pqc.AEAD = (*wrapper)(nil)

type tagInputs struct {
	domain  string
	key     []byte
	nonce   []byte
	aad     []byte
	origTag []byte
}

// ComputeTag computes the 32-byte CMT-4 CTX commitment tag into dst:
//
//	T_ctx = SHA-512/256(uint16_be(len(domain)) || domain || key(32B) ||
//	                    uint16_be(len(nonce)) || nonce ||
//	                    uint64_be(len(aad)) || aad || origTag(16B))
//
//nolint:complexity // exported API signature requires 6 parameters
func ComputeTag(dst *[CTXTagSize]byte, domain string, key, nonce, aad, origTag []byte) error {
	if dst == nil {
		return pqc.ErrInvalidInput
	}
	if len(key) != KeySize {
		return pqc.ErrInvalidKey
	}
	if len(domain) == 0 || len(domain) > MaxDomainLen {
		return pqc.ErrInvalidInput
	}
	if len(nonce) > MaxNonceLen || len(origTag) != OrigTagSize {
		return pqc.ErrInvalidInput
	}
	in := tagInputs{
		domain:  domain,
		key:     key,
		nonce:   nonce,
		aad:     aad,
		origTag: origTag,
	}
	secretmem.Do(func() {
		computeTagUnchecked(dst, in)
	})
	return nil
}

func computeTagUnchecked(dst *[CTXTagSize]byte, in tagInputs) {
	var u16 [2]byte
	var u64 [8]byte
	h := sha512.New512_256()

	binary.BigEndian.PutUint16(u16[:], uint16(len(in.domain))) //nolint:gosec // checked in [1, MaxDomainLen]
	_, _ = h.Write(u16[:])
	_, _ = io.WriteString(h, in.domain)

	_, _ = h.Write(in.key)

	binary.BigEndian.PutUint16(u16[:], uint16(len(in.nonce))) //nolint:gosec // checked in [0, MaxNonceLen]
	_, _ = h.Write(u16[:])
	_, _ = h.Write(in.nonce)

	binary.BigEndian.PutUint64(u64[:], uint64(len(in.aad)))
	_, _ = h.Write(u64[:])
	_, _ = h.Write(in.aad)

	_, _ = h.Write(in.origTag)
	_ = h.Sum(dst[:0])
	h.Reset()
	var zeroBlk [sha512.BlockSize]byte
	_, _ = h.Write(zeroBlk[:])
	h.Reset()
	subtleext.ClearBytes(u16[:])
	subtleext.ClearBytes(u64[:])
}

// New wraps an inner 16-byte-tag cipher.AEAD with a 32-byte SHA-512/256 CMT-4
// CTX commitment tag, producing a pqc.AEAD with 48-byte total tag overhead.
// If destroyInner is non-nil, it is invoked once when Destroy is called.
//
//nolint:complexity // exported API signature requires 5 parameters
func New(inner cipher.AEAD, key []byte, domain string, sec pqc.Security, destroyInner func()) (pqc.AEAD, error) {
	if inner == nil {
		return nil, pqc.ErrInvalidInput
	}
	if len(key) != KeySize {
		return nil, pqc.ErrInvalidKey
	}
	if inner.Overhead() != OrigTagSize {
		return nil, pqc.ErrInvalidInput
	}
	if len(domain) == 0 || len(domain) > MaxDomainLen {
		return nil, pqc.ErrInvalidInput
	}
	ns := inner.NonceSize()
	if ns < 0 || ns > MaxNonceLen {
		return nil, pqc.ErrInvalidInput
	}
	w := &wrapper{
		inner:        inner,
		destroyInner: destroyInner,
		domain:       domain,
		sec:          sec,
		nonceSize:    uint16(ns),
	}
	copy(w.key[:], key)
	return w, nil
}

type wrapper struct {
	mu sync.RWMutex
	// +checklocks:mu
	destroyed bool
	// +checklocks:mu
	inner cipher.AEAD
	// +checklocks:mu
	key [KeySize]byte
	// +checklocks:mu
	destroyInner func()
	// +checklocks:mu
	domain    string
	sec       pqc.Security
	nonceSize uint16
}

func (w *wrapper) NonceSize() int {
	if w == nil {
		return 0
	}
	return int(w.nonceSize)
}

func (w *wrapper) Overhead() int { return WireTagSize }

func (w *wrapper) Security() pqc.Security {
	if w == nil {
		return pqc.Security{}
	}
	return w.sec
}

// Support reports the backend for a live cipher without performing an operation.
func (w *wrapper) Support(op pqc.Operation) pqc.OperationSupport {
	if op != pqc.OpSeal && op != pqc.OpOpen {
		return pqc.OperationSupport{Reason: pqc.ErrUnsupportedSuite}
	}
	if w == nil {
		return pqc.OperationSupport{Reason: pqc.ErrInvalidKey}
	}
	w.mu.RLock()
	defer w.mu.RUnlock()
	if w.destroyed {
		return pqc.OperationSupport{Reason: pqc.ErrKeyDestroyed}
	}
	return pqc.OperationSupport{Backend: pqc.BackendMixed, Allowed: true}
}

// Seal encrypts and authenticates plaintext and appends the 16-byte inner tag
// followed by the 32-byte SHA-512/256 CTX commitment tag.
//
// nopanic:allow-stdlib-aead-seal
func (w *wrapper) Seal(dst, nonce, plaintext, additionalData []byte) []byte {
	if w == nil {
		panic("ctxaead: nil cipher")
	}
	if len(nonce) != int(w.nonceSize) {
		panic("ctxaead: incorrect nonce length")
	}
	w.mu.RLock()
	defer w.mu.RUnlock()
	if w.destroyed {
		panic(pqc.ErrKeyDestroyed)
	}
	if len(plaintext) > math.MaxInt-WireTagSize {
		panic(pqc.ErrMessageTooLarge)
	}
	ov := overlapInput{dst: dst, nonce: nonce, src: plaintext, aad: additionalData}
	if err := checkSealOverlap(ov, len(plaintext)); err != nil {
		panic(err)
	}
	baseLen := len(dst)
	out := w.inner.Seal(dst, nonce, plaintext, additionalData)
	if len(out) < OrigTagSize || len(out)-OrigTagSize < baseLen {
		panic("ctxaead: inner AEAD produced short output")
	}
	tagOff := len(out) - OrigTagSize
	origTag := out[tagOff:]
	var ctxTag [CTXTagSize]byte
	if err := ComputeTag(&ctxTag, w.domain, w.key[:], nonce, additionalData, origTag); err != nil {
		subtleext.Clear32(&ctxTag)
		panic(err)
	}
	out = append(out, ctxTag[:]...)
	subtleext.Clear32(&ctxTag)
	return out
}

func splitWireCiphertext(ciphertext []byte) (ctAndOrig, origTag, wantCtx []byte, ok bool) {
	if len(ciphertext) < WireTagSize {
		return nil, nil, nil, false
	}
	ctAndOrigEnd := len(ciphertext) - CTXTagSize
	ptLen := len(ciphertext) - WireTagSize
	ctAndOrig = ciphertext[:ctAndOrigEnd]
	if ptLen < 0 || ptLen > len(ctAndOrig) {
		return nil, nil, nil, false
	}
	return ctAndOrig, ctAndOrig[ptLen:], ciphertext[ctAndOrigEnd:], true
}

func (w *wrapper) Open(dst, nonce, ciphertext, additionalData []byte) ([]byte, error) {
	if w == nil {
		return nil, pqc.ErrInvalidKey
	}
	if len(nonce) != int(w.nonceSize) {
		return nil, pqc.ErrInvalidInput
	}
	w.mu.RLock()
	defer w.mu.RUnlock()
	if w.destroyed {
		return nil, pqc.ErrKeyDestroyed
	}
	ctAndOrig, origTag, wantCtx, ok := splitWireCiphertext(ciphertext)
	if !ok {
		return nil, pqc.ErrOpenFailed
	}
	ptLen := len(ciphertext) - WireTagSize
	ov := overlapInput{dst: dst, nonce: nonce, src: ciphertext, aad: additionalData}
	if err := checkOverlap(ov, ptLen); err != nil {
		return nil, err
	}
	if !w.verifyCTXTag(nonce, additionalData, origTag, wantCtx) {
		wipeDstTail(dst, ptLen)
		return nil, pqc.ErrOpenFailed
	}
	pt, err := w.inner.Open(dst, nonce, ctAndOrig, additionalData)
	if err != nil {
		wipeDstTail(dst, ptLen)
		if errors.Is(err, pqc.ErrKeyDestroyed) {
			return nil, pqc.ErrKeyDestroyed
		}
		return nil, pqc.ErrOpenFailed
	}
	return pt, nil
}

//ct:strict
//go:noinline
func equalCTXTag(got, want *[CTXTagSize]byte) uint8 {
	return subtleext.Equal32(got, want)
}

// +checklocksread:w.mu
func (w *wrapper) verifyCTXTag(nonce, additionalData, origTag, wantSlice []byte) bool {
	var wantCtx [CTXTagSize]byte
	var gotCtx [CTXTagSize]byte
	copy(wantCtx[:], wantSlice)
	err := ComputeTag(&gotCtx, w.domain, w.key[:], nonce, additionalData, origTag)
	eq := equalCTXTag(&gotCtx, &wantCtx)
	subtleext.Clear32(&gotCtx)
	subtleext.Clear32(&wantCtx)
	return err == nil && eq == 1
}

//go:noinline
func (w *wrapper) Destroy() {
	if w == nil {
		return
	}
	w.mu.Lock()
	defer w.mu.Unlock()
	if w.destroyed {
		return
	}
	subtleext.Clear32(&w.key)
	fn := w.destroyInner
	w.destroyInner = nil
	w.inner = nil
	w.destroyed = true
	if fn != nil {
		fn() // zeroize:callback-destroy
	}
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

func checkSealOverlap(in overlapInput, ptLen int) error {
	if err := checkOverlap(in, ptLen+OrigTagSize); err != nil {
		return err
	}
	return checkOverlap(in, ptLen+WireTagSize)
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

func wipeDstTail(dst []byte, n int) {
	if tail, ok := spareDstSlice(dst, n); ok {
		subtleext.ClearBytes(tail)
	}
}
