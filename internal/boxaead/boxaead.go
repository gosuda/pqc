// Package boxaead implements the shared CMT-4 single-shot AEAD and STREAM framing engine
// used by secretbox, sealbox, and authbox.
package boxaead

import (
	"crypto/fips140"

	"golang.org/x/crypto/chacha20poly1305"

	"gosuda.org/pqc"
	"gosuda.org/pqc/aead/aegis256"
	"gosuda.org/pqc/aead/aesgcmsiv"
	"gosuda.org/pqc/aead/xaes256gcm"
	"gosuda.org/pqc/internal/ctxaead"
	"gosuda.org/pqc/internal/secretmem"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/internal/wire"
)

const (
	// SymKeySize is the uniform 256-bit key size across all CMT-4 box AEADs.
	SymKeySize = 32
	// SaltSize is the 32-byte maximum nonce/salt size for secretbox suites.
	SaltSize = 32
	// CTXTagSize is the 32-byte commitment tag appended after the 16-byte AEAD tag.
	CTXTagSize = 32
	// OrigTagSize is the 16-byte authentication tag of XChaCha20-Poly1305, XAES-256-GCM, and AES-256-GCM-SIV.
	OrigTagSize = 16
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
	spec, ok := lookupBoxAEADSuiteCore(uint16(aeadID))
	if !ok {
		return 0, pqc.ErrUnsupportedSuite
	}
	return spec.NonceSize, nil
}

// TagSize returns the wire authentication tag length in bytes for aeadID.
func TagSize(aeadID pqc.AEADID) (int, error) {
	spec, ok := lookupBoxAEADSuiteCore(uint16(aeadID))
	if !ok {
		return 0, pqc.ErrUnsupportedSuite
	}
	return spec.TagSize, nil
}

// CheckRuntimeSupport rejects box AEADs unavailable in strict FIPS mode.
func CheckRuntimeSupport(aeadID pqc.AEADID) error {
	if fips140.Enforced() && (aeadID == pqc.AEADXAES256GCMCTX || aeadID == pqc.AEADXChaCha20Poly1305CTX) {
		return pqc.ErrUnsupportedSuite
	}
	return nil
}

// CheckAEADLimits enforces per-AEAD message and AAD byte-length ceilings.
func CheckAEADLimits(aeadID pqc.AEADID, ptLen, aadLen uint64) error {
	supported, within := checkAEADLimitsCore(uint16(aeadID), ptLen, aadLen)
	if !supported {
		return pqc.ErrUnsupportedSuite
	}
	if !within {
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
	case pqc.AEADXAES256GCMCTX:
		return domCTXXAES
	case pqc.AEADAES256GCMSIVDetCTX:
		return domCTXGCMSIV
	default:
		return ""
	}
}

func (op Op) computeCTXTag(origTag []byte) ([CTXTagSize]byte, error) {
	var out [CTXTagSize]byte
	if err := ctxaead.ComputeTag(&out, op.ctxDom, op.Key[:], op.Nonce, op.AAD, origTag); err != nil {
		subtleext.Clear32(&out)
		return [CTXTagSize]byte{}, err
	}
	return out, nil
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
	c := aegis256.NewCipher(op.Key)
	out, err := c.SealCMT(dst, op.Nonce, plaintext, op.AAD)
	c.Clear()
	return out, err
}

// OpenAEGIS256CMT verifies and decrypts ciphertext directly via AEGIS-256-CMT with zero heap allocations
// when dst has sufficient spare capacity.
func OpenAEGIS256CMT(op AEGIS256CMTOp, dst, ciphertext []byte) ([]byte, error) {
	supported, ctOK, within := validateOpenCiphertextLenCore(uint16(pqc.AEADAEGIS256CMT), len(ciphertext), uint64(len(op.AAD)))
	if !supported || !ctOK {
		return nil, pqc.ErrOpenFailed
	}
	if !within {
		return nil, pqc.ErrMessageTooLarge
	}
	c := aegis256.NewCipher(op.Key)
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
	if op.Key == nil {
		return nil, pqc.ErrInvalidKey
	}
	if err := CheckRuntimeSupport(op.AEADID); err != nil {
		return nil, err
	}
	if err := CheckAEADLimits(op.AEADID, uint64(len(plaintext)), uint64(len(op.AAD))); err != nil {
		return nil, err
	}
	if op.AEADID == pqc.AEADAEGIS256CMT {
		if len(op.Nonce) != aegis256.NonceSize {
			return nil, pqc.ErrInvalidInput
		}
		var n [aegis256.NonceSize]byte
		copy(n[:], op.Nonce)
		c := aegis256.NewCipher(op.Key)
		out, err := c.SealCMT(dst, &n, plaintext, op.AAD)
		c.Clear()
		subtleext.Clear32(&n)
		return out, err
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
	var rawOut []byte
	var sealErr error
	secretmem.Do(func() {
		rawOut, sealErr = rawSeal(op, dst, plaintext)
	})
	if sealErr != nil {
		return nil, sealErr
	}
	out := rawOut
	if len(out) < baseLen+OrigTagSize {
		if baseLen < len(out) {
			subtleext.ClearBytes(out[baseLen:])
		}
		return nil, pqc.ErrInvalidInput
	}
	origTag := out[len(out)-OrigTagSize:]
	ctxTag, err := op.computeCTXTag(origTag)
	if err != nil {
		subtleext.ClearBytes(out[baseLen:])
		return nil, err
	}
	out = append(out, ctxTag[:]...)
	subtleext.Clear32(&ctxTag)
	return out, nil
}

func openCore(op Op, dst, ciphertext []byte) ([]byte, error) {
	if op.Key == nil {
		return nil, pqc.ErrOpenFailed
	}
	if err := CheckRuntimeSupport(op.AEADID); err != nil {
		return nil, err
	}
	supported, ctOK, within := validateOpenCiphertextLenCore(uint16(op.AEADID), len(ciphertext), uint64(len(op.AAD)))
	if !supported || !ctOK {
		return nil, pqc.ErrOpenFailed
	}
	if !within {
		return nil, pqc.ErrMessageTooLarge
	}
	if op.AEADID == pqc.AEADAEGIS256CMT {
		if len(op.Nonce) != aegis256.NonceSize {
			return nil, pqc.ErrOpenFailed
		}
		var n [aegis256.NonceSize]byte
		copy(n[:], op.Nonce)
		c := aegis256.NewCipher(op.Key)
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
	ctAndOrigEnd, origTagStart, ctxTagStart, okLayout := splitCTXDeriveLayoutCore(uint16(op.AEADID), len(ciphertext))
	if !okLayout {
		return nil, pqc.ErrOpenFailed
	}
	ctAndOrig := ciphertext[:ctAndOrigEnd]
	origTag := ciphertext[origTagStart:ctAndOrigEnd]
	var wantCTX [CTXTagSize]byte
	copy(wantCTX[:], ciphertext[ctxTagStart:])

	// Verify CTX commitment tag in constant time BEFORE calling AEAD Open.
	gotCTX, tagErr := op.computeCTXTag(origTag)
	ok := subtleext.Equal32(&gotCTX, &wantCTX)
	subtleext.Clear32(&gotCTX)
	subtleext.Clear32(&wantCTX)
	if tagErr != nil || ok != 1 {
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
	case pqc.AEADXAES256GCMCTX:
		a, err := xaes256gcm.New(op.Key[:])
		if err != nil {
			return nil, pqc.ErrInvalidKey
		}
		defer a.Destroy()
		return a.Seal(dst, op.Nonce, plaintext, op.AAD), nil
	case pqc.AEADAES256GCMSIVDetCTX:
		var n [aesgcmsiv.NonceSize]byte
		copy(n[:], op.Nonce)
		c := aesgcmsiv.NewCipher(op.Key)
		out, err := c.Seal(dst, &n, plaintext, op.AAD)
		c.Clear()
		return out, err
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
	case pqc.AEADXAES256GCMCTX:
		a, err := xaes256gcm.New(op.Key[:])
		if err != nil {
			return nil, pqc.ErrOpenFailed
		}
		defer a.Destroy()
		return a.Open(dst, op.Nonce, ctAndOrig, op.AAD)
	case pqc.AEADAES256GCMSIVDetCTX:
		var n [aesgcmsiv.NonceSize]byte
		copy(n[:], op.Nonce)
		c := aesgcmsiv.NewCipher(op.Key)
		pt, err := c.Open(dst, &n, ctAndOrig, op.AAD)
		c.Clear()
		return pt, err
	default:
		return nil, pqc.ErrUnsupportedSuite
	}
}
