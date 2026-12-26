// Package boxaead implements the shared CMT-4 single-shot AEAD and STREAM framing engine
// used by secretbox, sealbox, authbox, and authbox/psk.
package boxaead

import (
	"crypto/aes"
	"crypto/cipher"
	"crypto/fips140"
	"crypto/sha3"
	"encoding/binary"

	"golang.org/x/crypto/chacha20poly1305"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/aegis256"
	"gosuda.org/pqc/internal/aesgcmsiv"
	"gosuda.org/pqc/internal/keccak"
	"gosuda.org/pqc/internal/secretmem"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/internal/wire"
)

const (
	// SymKeySize is the uniform 256-bit key size across all CMT-4 box AEADs.
	SymKeySize = 32
	// SaltSize is the 32-byte salt/nonce size for randomized secretbox suites.
	SaltSize = 32
	// CTXTagSize is the 32-byte commitment tag appended after the 16-byte AEAD tag.
	CTXTagSize = 32
	// OrigTagSize is the 16-byte authentication tag of XChaCha20-Poly1305, AES-256-GCM, and AES-256-GCM-SIV.
	OrigTagSize = 16
)

const (
	domSBXChaCha   = "gosuda.pqc.sb.xchacha.v1"
	domSBAESGCM    = "gosuda.pqc.sb.aesgcm.v1"
	domSBGCMSIV    = "gosuda.pqc.sb.gcmsiv.v1"
	domCTXChaCha   = "gosuda.pqc.sb.xchacha.ctx.v1"
	domCTXAESGCM   = "gosuda.pqc.sb.aesgcm.ctx.v1"
	domCTXGCMSIV   = "gosuda.pqc.sb.gcmsiv.ctx.v1"
	domStreamInit  = "gosuda.pqc.stream.init.v1"
	domStreamCTX   = "gosuda.pqc.stream.ctx.v1"
	domStreamRekey = "gosuda.pqc.stream.rekey.v1"
)

// Op carries key, nonce, and AEAD inputs for CMT-4 single-shot encryption/decryption.
type Op struct {
	AEADID pqc.AEADID
	Key    *[SymKeySize]byte
	Nonce  []byte
	AAD    []byte
	ctxDom string
}

// NonceSize returns the AEAD nonce length in bytes for aeadID.
func NonceSize(aeadID pqc.AEADID) (int, error) {
	switch aeadID {
	case pqc.AEADAEGIS256CMT:
		return aegis256.NonceSize, nil
	case pqc.AEADXChaCha20Poly1305CTX:
		return chacha20poly1305.NonceSizeX, nil
	case pqc.AEADAES256GCMCTX, pqc.AEADAES256GCMSIVCTX, pqc.AEADAES256GCMSIVDetCTX:
		return 12, nil
	default:
		return 0, pqc.ErrUnsupportedSuite
	}
}

// TagSize returns the wire authentication tag length in bytes for aeadID.
func TagSize(aeadID pqc.AEADID) (int, error) {
	switch aeadID {
	case pqc.AEADAEGIS256CMT:
		return aegis256.TagSize256, nil
	case pqc.AEADXChaCha20Poly1305CTX, pqc.AEADAES256GCMCTX, pqc.AEADAES256GCMSIVCTX, pqc.AEADAES256GCMSIVDetCTX:
		return OrigTagSize + CTXTagSize, nil
	default:
		return 0, pqc.ErrUnsupportedSuite
	}
}

func aeadByteLimits(aeadID pqc.AEADID) (maxPT, maxAAD uint64, ok bool) {
	const (
		maxAEGISPlaintext  uint64 = (1 << 61) - 1
		maxChaChaPlaintext uint64 = (1 << 38) - 64
		maxAESGCMPlaintext uint64 = (1 << 36) - 32
		maxAESGCMAAD       uint64 = (1 << 61) - 1
		maxRFC8452Bytes    uint64 = 1 << 36
		noAADLimit         uint64 = ^uint64(0)
	)
	switch aeadID {
	case pqc.AEADAEGIS256CMT:
		return maxAEGISPlaintext, noAADLimit, true
	case pqc.AEADXChaCha20Poly1305CTX:
		return maxChaChaPlaintext, noAADLimit, true
	case pqc.AEADAES256GCMCTX:
		return maxAESGCMPlaintext, maxAESGCMAAD, true
	case pqc.AEADAES256GCMSIVCTX, pqc.AEADAES256GCMSIVDetCTX:
		return maxRFC8452Bytes, maxRFC8452Bytes, true
	default:
		return 0, 0, false
	}
}

// CheckAEADLimits enforces per-AEAD message and AAD byte-length ceilings.
func CheckAEADLimits(aeadID pqc.AEADID, ptLen, aadLen uint64) error {
	maxPT, maxAAD, ok := aeadByteLimits(aeadID)
	if !ok {
		return pqc.ErrUnsupportedSuite
	}
	if ptLen > maxPT || aadLen > maxAAD {
		return pqc.ErrMessageTooLarge
	}
	return nil
}

// AppendSingleAAD appends header || LP64(userAAD) to dst without allocating when dst has capacity.
func AppendSingleAAD(dst, header, userAAD []byte) []byte {
	dst = append(dst, header...)
	return wire.AppendLP64(dst, userAAD)
}

func ctxDomain(aeadID pqc.AEADID) string {
	switch aeadID {
	case pqc.AEADXChaCha20Poly1305CTX:
		return domCTXChaCha
	case pqc.AEADAES256GCMCTX:
		return domCTXAESGCM
	case pqc.AEADAES256GCMSIVCTX, pqc.AEADAES256GCMSIVDetCTX:
		return domCTXGCMSIV
	default:
		return ""
	}
}

func sbKDFDomain(aeadID pqc.AEADID) string {
	switch aeadID {
	case pqc.AEADXChaCha20Poly1305CTX:
		return domSBXChaCha
	case pqc.AEADAES256GCMCTX:
		return domSBAESGCM
	case pqc.AEADAES256GCMSIVCTX:
		return domSBGCMSIV
	default:
		return ""
	}
}

// DeriveSecretBoxKeyNonce derives subkey(32B) and nonce(nonceLen) into stack arrays for secretbox suites 0x0002-0x0004.
func DeriveSecretBoxKeyNonce(aeadID pqc.AEADID, fixedHeader, key, salt []byte) (subkey [32]byte, nonce [32]byte, nonceLen int, err error) {
	nn, err := NonceSize(aeadID)
	if err != nil {
		return subkey, nonce, 0, err
	}
	dom := sbKDFDomain(aeadID)
	if dom == "" {
		return subkey, nonce, 0, pqc.ErrUnsupportedSuite
	}
	var buf [32 + 32]byte
	if fips140.Enabled() {
		xof := sha3.NewSHAKE256()
		_, _ = xof.Write([]byte(dom))
		_, _ = xof.Write(fixedHeader)
		_, _ = xof.Write(key)
		_, _ = xof.Write(salt)
		_, _ = xof.Read(buf[:32+nn])
	} else {
		secretmem.Do(func() {
			xof := keccak.NewSHAKE256()
			xof.Write([]byte(dom))
			xof.Write(fixedHeader)
			xof.Write(key)
			xof.Write(salt)
			xof.Read(buf[:32+nn])
			xof.Zeroize()
		})
	}

	copy(subkey[:], buf[:32])
	copy(nonce[:nn], buf[32:32+nn])
	subtleext.ClearBytes(buf[:])
	return subkey, nonce, nn, nil
}

func (op Op) computeCTXTag(origTag []byte) [CTXTagSize]byte {
	var lenBuf [8]byte
	binary.BigEndian.PutUint64(lenBuf[:], uint64(len(op.AAD)))

	var out [CTXTagSize]byte
	if fips140.Enabled() {
		h := sha3.New256()
		_, _ = h.Write([]byte(op.ctxDom))
		_, _ = h.Write(op.Key[:])
		_, _ = h.Write(op.Nonce)
		_, _ = h.Write(lenBuf[:])
		_, _ = h.Write(op.AAD)
		_, _ = h.Write(origTag)
		h.Sum(out[:0])
		return out
	}
	secretmem.Do(func() {
		h := keccak.NewSHA3256()
		h.Write([]byte(op.ctxDom))
		h.Write(op.Key[:])
		h.Write(op.Nonce)
		h.Write(lenBuf[:])
		h.Write(op.AAD)
		h.Write(origTag)
		h.Read(out[:])
		h.Zeroize()
	})
	return out
}

// AEGIS256CMTOp carries key, nonce, and AAD for zero-allocation AEGIS-256-CMT operations.
type AEGIS256CMTOp struct {
	Key   *[SymKeySize]byte
	Nonce *[aegis256.NonceSize]byte
	AAD   []byte
}

// SealAEGIS256CMT encrypts plaintext directly via AEGIS-256-CMT with zero heap allocations
// when dst has sufficient spare capacity.
func SealAEGIS256CMT(op AEGIS256CMTOp, dst, plaintext []byte) ([]byte, error) {
	if err := CheckAEADLimits(pqc.AEADAEGIS256CMT, uint64(len(plaintext)), uint64(len(op.AAD))); err != nil {
		return nil, err
	}
	c := aegis256.New(op.Key)
	out := c.SealCMT(dst, op.Nonce, plaintext, op.AAD)
	c.Clear()
	return out, nil
}

// OpenAEGIS256CMT verifies and decrypts ciphertext directly via AEGIS-256-CMT with zero heap allocations
// when dst has sufficient spare capacity.
func OpenAEGIS256CMT(op AEGIS256CMTOp, dst, ciphertext []byte) ([]byte, error) {
	if len(ciphertext) < aegis256.TagSize256 {
		return nil, pqc.ErrOpenFailed
	}
	ptLen := uint64(len(ciphertext)) - aegis256.TagSize256
	if err := CheckAEADLimits(pqc.AEADAEGIS256CMT, ptLen, uint64(len(op.AAD))); err != nil {
		return nil, err
	}
	c := aegis256.New(op.Key)
	pt, err := c.OpenCMT(dst, op.Nonce, ciphertext, op.AAD)
	c.Clear()
	return pt, err
}

// SealSingle encrypts plaintext using the CMT-4 single-shot AEAD in op, appending ciphertext || tag to dst.
func SealSingle(op Op, dst, plaintext []byte) ([]byte, error) {
	op.ctxDom = ctxDomain(op.AEADID)
	return sealCore(op, dst, plaintext)
}

// OpenSingle verifies and decrypts ciphertext || tag using the CMT-4 single-shot AEAD in op.
func OpenSingle(op Op, dst, ciphertext []byte) ([]byte, error) {
	op.ctxDom = ctxDomain(op.AEADID)
	return openCore(op, dst, ciphertext)
}

func sealCore(op Op, dst, plaintext []byte) ([]byte, error) {
	if err := CheckAEADLimits(op.AEADID, uint64(len(plaintext)), uint64(len(op.AAD))); err != nil {
		return nil, err
	}
	if op.AEADID == pqc.AEADAEGIS256CMT {
		if len(op.Nonce) != aegis256.NonceSize {
			return nil, pqc.ErrInvalidInput
		}
		var n [aegis256.NonceSize]byte
		copy(n[:], op.Nonce)
		c := aegis256.New(op.Key)
		out := c.SealCMT(dst, &n, plaintext, op.AAD)
		c.Clear()
		subtleext.Clear32(&n)
		return out, nil
	}
	return sealCTX(op, dst, plaintext)
}

func sealCTX(op Op, dst, plaintext []byte) ([]byte, error) {
	nn, err := NonceSize(op.AEADID)
	if err != nil {
		return nil, err
	}
	if len(op.Nonce) != nn {
		return nil, pqc.ErrInvalidInput
	}
	baseLen := len(dst)
	var out []byte
	var sealErr error
	secretmem.Do(func() {
		out, sealErr = rawSeal(op, dst, plaintext)
	})
	if sealErr != nil {
		return nil, sealErr
	}
	if len(out) < baseLen+OrigTagSize {
		return nil, pqc.ErrInvalidInput
	}
	origTag := out[len(out)-OrigTagSize:]
	ctxTag := op.computeCTXTag(origTag)
	out = append(out, ctxTag[:]...)
	subtleext.Clear32(&ctxTag)
	return out, nil
}

func openCore(op Op, dst, ciphertext []byte) ([]byte, error) {
	tagSz, err := TagSize(op.AEADID)
	if err != nil || tagSz < 0 {
		return nil, pqc.ErrOpenFailed
	}
	if len(ciphertext) < tagSz {
		return nil, pqc.ErrOpenFailed
	}
	ptLen := uint64(len(ciphertext)) - uint64(tagSz)
	if err := CheckAEADLimits(op.AEADID, ptLen, uint64(len(op.AAD))); err != nil {
		return nil, err
	}
	if op.AEADID == pqc.AEADAEGIS256CMT {
		if len(op.Nonce) != aegis256.NonceSize {
			return nil, pqc.ErrOpenFailed
		}
		var n [aegis256.NonceSize]byte
		copy(n[:], op.Nonce)
		c := aegis256.New(op.Key)
		pt, err := c.OpenCMT(dst, &n, ciphertext, op.AAD)
		c.Clear()
		subtleext.Clear32(&n)
		return pt, err
	}
	return openCTX(op, dst, ciphertext)
}

func openCTX(op Op, dst, ciphertext []byte) ([]byte, error) {
	nn, err := NonceSize(op.AEADID)
	if err != nil || len(op.Nonce) != nn {
		return nil, pqc.ErrOpenFailed
	}
	if len(ciphertext) < OrigTagSize+CTXTagSize {
		return nil, pqc.ErrOpenFailed
	}
	ctAndOrig := ciphertext[:len(ciphertext)-CTXTagSize]
	origTag := ctAndOrig[len(ctAndOrig)-OrigTagSize:]
	var wantCTX [CTXTagSize]byte
	copy(wantCTX[:], ciphertext[len(ciphertext)-CTXTagSize:])

	// Verify CTX commitment tag in constant time BEFORE calling AEAD Open.
	gotCTX := op.computeCTXTag(origTag)
	ok := subtleext.Equal32(&gotCTX, &wantCTX)
	subtleext.Clear32(&gotCTX)
	subtleext.Clear32(&wantCTX)
	if ok != 1 {
		return nil, pqc.ErrOpenFailed
	}
	var pt []byte
	var openErr error
	secretmem.Do(func() {
		pt, openErr = rawOpen(op, dst, ctAndOrig)
	})
	if openErr != nil {
		return nil, pqc.ErrOpenFailed
	}
	return pt, nil
}

func rawSeal(op Op, dst, plaintext []byte) ([]byte, error) {
	switch op.AEADID {
	case pqc.AEADXChaCha20Poly1305CTX:
		a, err := chacha20poly1305.NewX(op.Key[:])
		if err != nil {
			return nil, pqc.ErrInvalidKey
		}
		return a.Seal(dst, op.Nonce, plaintext, op.AAD), nil
	case pqc.AEADAES256GCMCTX:
		a, err := newAESGCM(op.Key)
		if err != nil {
			return nil, err
		}
		return a.Seal(dst, op.Nonce, plaintext, op.AAD), nil
	case pqc.AEADAES256GCMSIVCTX, pqc.AEADAES256GCMSIVDetCTX:
		var n [aesgcmsiv.NonceSize]byte
		copy(n[:], op.Nonce)
		c := aesgcmsiv.New(op.Key)
		out := c.Seal(dst, &n, plaintext, op.AAD)
		c.Clear()
		return out, nil
	default:
		return nil, pqc.ErrUnsupportedSuite
	}
}

func rawOpen(op Op, dst, ctAndOrig []byte) ([]byte, error) {
	switch op.AEADID {
	case pqc.AEADXChaCha20Poly1305CTX:
		a, err := chacha20poly1305.NewX(op.Key[:])
		if err != nil {
			return nil, pqc.ErrOpenFailed
		}
		return a.Open(dst, op.Nonce, ctAndOrig, op.AAD)
	case pqc.AEADAES256GCMCTX:
		a, err := newAESGCM(op.Key)
		if err != nil {
			return nil, pqc.ErrOpenFailed
		}
		return a.Open(dst, op.Nonce, ctAndOrig, op.AAD)
	case pqc.AEADAES256GCMSIVCTX, pqc.AEADAES256GCMSIVDetCTX:
		var n [aesgcmsiv.NonceSize]byte
		copy(n[:], op.Nonce)
		c := aesgcmsiv.New(op.Key)
		pt, err := c.Open(dst, &n, ctAndOrig, op.AAD)
		c.Clear()
		return pt, err
	default:
		return nil, pqc.ErrUnsupportedSuite
	}
}

func newAESGCM(key *[32]byte) (cipher.AEAD, error) {
	blk, err := aes.NewCipher(key[:])
	if err != nil {
		return nil, pqc.ErrInvalidKey
	}
	a, err := cipher.NewGCM(blk)
	if err != nil {
		return nil, pqc.ErrInvalidKey
	}
	return a, nil
}
