package statecore

import (
	"crypto/aes"
	"crypto/cipher"
	"crypto/rand"

	"gosuda.org/pqc"
	"gosuda.org/pqc/conservative/internal/keccak"
	"gosuda.org/pqc/conservative/internal/subtleext"
)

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

// SealKeyBlob encrypts and authenticates stateful private key material under wrapKey,
// binding hdr.SchemeID, hdr.ParamID, and hdr.KeyID as AAD.
func SealKeyBlob(wrapKey []byte, hdr BlobHeader, plaintext []byte) ([]byte, error) {
	totalLen, aadEnd, ctOff, wantCTLen, code := computeBlobSealLayoutCore(len(wrapKey), len(plaintext), hdr.SchemeID)
	if code != blobErrOK {
		return nil, blobErrToError(code)
	}
	var wk [WrapKeySize]byte
	if !copyWrapKeyCore(&wk, wrapKey) {
		return nil, pqc.ErrInvalidInput
	}
	defer subtleext.Clear32(&wk)

	var subkey [32]byte
	deriveWrapKey(&subkey, &wk, hdr.SchemeID, hdr.KeyID)
	defer subtleext.Clear32(&subkey)

	blk, err := aes.NewCipher(subkey[:])
	if err != nil {
		return nil, err
	}
	if blk == nil {
		return nil, pqc.ErrInvalidInput
	}
	gcm, err := cipher.NewGCM(blk)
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

// OpenKeyBlob authenticates and decrypts a GPQS sealed blob, verifying expectedScheme.
func OpenKeyBlob(blob, wrapKey []byte, expectedScheme uint16) (paramID uint32, keyID [32]byte, plaintext []byte, err error) {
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

	var subkey [32]byte
	deriveWrapKey(&subkey, &wk, expectedScheme, keyID)
	defer subtleext.Clear32(&subkey)

	blk, err := aes.NewCipher(subkey[:])
	if err != nil {
		return 0, [32]byte{}, nil, err
	}
	if blk == nil {
		return 0, [32]byte{}, nil, pqc.ErrOpenFailed
	}
	gcm, err := cipher.NewGCM(blk)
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
