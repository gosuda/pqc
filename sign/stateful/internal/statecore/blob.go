package statecore

import (
	"crypto/aes"
	"crypto/cipher"
	"crypto/fips140"
	"crypto/rand"
	"errors"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/keccak"
	"gosuda.org/pqc/internal/subtleext"
)

var errPrivatePolicy = errors.Join(pqc.ErrPolicyViolation, pqc.ErrUnsupportedSuite)

// PrivateOperation checks the execution policy for stateful private keys.
func PrivateOperation() error {
	if fips140.Enforced() {
		return errPrivatePolicy
	}
	return nil
}

func blobErrToError(code uint8) error {
	switch code {
	case blobErrOK:
		return nil
	case blobErrInvalidKey:
		return pqc.ErrInvalidKey
	case blobErrSuiteMismatch:
		return pqc.ErrSuiteMismatch
	case blobErrOpenFailed:
		return pqc.ErrOpenFailed
	default:
		return pqc.ErrInvalidInput
	}
}

func deriveWrapKey(out *[32]byte, wrapKey *[WrapKeySize]byte, schemeID uint16, keyID [32]byte) {
	xof := keccak.NewSHAKE256()
	xof.Write([]byte("gosuda.pqc.stateful.wrap.v1"))
	s2 := encodeSchemeIDBECore(schemeID)
	xof.Write(s2[:])
	xof.Write(keyID[:])
	xof.Write(wrapKey[:])
	xof.Read(out[:])
	xof.Zeroize()
}

func newBlobGCM(wrapKey *[WrapKeySize]byte, schemeID uint16, keyID [32]byte) (cipher.AEAD, error) {
	var subkey [32]byte
	deriveWrapKey(&subkey, wrapKey, schemeID, keyID)
	defer subtleext.Clear32(&subkey)

	blk, err := aes.NewCipher(subkey[:])
	if err != nil {
		return nil, err
	}
	return cipher.NewGCM(blk)
}

// SealKeyBlob encrypts and authenticates stateful private key material under wrapKey,
// binding hdr.SchemeID, hdr.ParamID, and hdr.KeyID as AAD.
func SealKeyBlob(wrapKey []byte, hdr BlobHeader, plaintext []byte) ([]byte, error) {
	if len(wrapKey) != WrapKeySize {
		return nil, pqc.ErrInvalidInput
	}
	if err := PrivateOperation(); err != nil {
		return nil, err
	}
	totalLen, aadEnd, ctOff, wantCTLen, code := computeBlobSealLayoutCore(len(wrapKey), len(plaintext), hdr.SchemeID)
	if code != blobErrOK {
		return nil, blobErrToError(code)
	}
	var wk [WrapKeySize]byte
	if !copyWrapKeyCore(&wk, wrapKey) {
		return nil, pqc.ErrInvalidInput
	}
	defer subtleext.Clear32(&wk)

	gcm, err := newBlobGCM(&wk, hdr.SchemeID, hdr.KeyID)
	if err != nil {
		return nil, err
	}
	if gcm == nil {
		return nil, pqc.ErrInvalidInput
	}

	var nonce [blobNonceSize]byte
	_, _ = rand.Read(nonce[:])

	out := make([]byte, totalLen)
	if !encodeBlobHeaderCore(out, hdr, &nonce) {
		return nil, pqc.ErrInvalidInput
	}
	aad := out[:aadEnd]
	ct := gcm.Seal(out[ctOff:ctOff], nonce[:], plaintext, aad)
	if len(ct) != wantCTLen {
		return nil, pqc.ErrInvalidInput
	}
	return out, nil
}

// CheckOpenKeyBlob checks the wrapping key shape and private operation policy.
func CheckOpenKeyBlob(wrapKey []byte) error {
	if len(wrapKey) != WrapKeySize {
		return pqc.ErrInvalidKey
	}
	return PrivateOperation()
}

// OpenKeyBlob authenticates and decrypts a GPQS sealed blob, verifying expectedScheme.
func OpenKeyBlob(blob, wrapKey []byte, expectedScheme uint16) (paramID uint32, keyID [32]byte, plaintext []byte, err error) {
	if err := CheckOpenKeyBlob(wrapKey); err != nil {
		return 0, [32]byte{}, nil, err
	}
	paramID, aadEnd, nonceOff, nonceEnd, ctOff, code := parseBlobHeaderCore(blob, len(wrapKey), expectedScheme, &keyID)
	if code != blobErrOK {
		return 0, [32]byte{}, nil, blobErrToError(code)
	}
	nonce := blob[nonceOff:nonceEnd]
	aad := blob[:aadEnd]

	var wk [WrapKeySize]byte
	if !copyWrapKeyCore(&wk, wrapKey) {
		return 0, [32]byte{}, nil, pqc.ErrInvalidKey
	}
	defer subtleext.Clear32(&wk)

	gcm, err := newBlobGCM(&wk, expectedScheme, keyID)
	if err != nil {
		return 0, [32]byte{}, nil, err
	}
	if gcm == nil {
		return 0, [32]byte{}, nil, pqc.ErrOpenFailed
	}
	pt, err := gcm.Open(nil, nonce, blob[ctOff:], aad)
	if err != nil {
		return 0, [32]byte{}, nil, pqc.ErrOpenFailed
	}
	return paramID, keyID, pt, nil
}
