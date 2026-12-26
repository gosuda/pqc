package statecore

import (
	"crypto/aes"
	"crypto/cipher"
	"crypto/rand"
	"encoding/binary"

	"gosuda.org/pqc"
	"gosuda.org/pqc/conservative/internal/keccak"
	"gosuda.org/pqc/conservative/internal/subtleext"
)

const (
	blobMagic   = "GPQS"
	blobVersion = uint8(0x01)
	// blobHeaderSize = Magic(4) + Version(1) + SchemeID(2) + ParamID(4) + KeyID(32) + Nonce(12) = 55 bytes.
	blobHeaderSize = 4 + 1 + 2 + 4 + 32 + 12
	blobTagSize    = 16
	// WrapKeySize is the 32-byte key-wrapping key length required for sealed stateful private keys.
	WrapKeySize = 32
)

// Scheme identifiers embedded in GPQS sealed blobs.
const (
	SchemeLMS  uint16 = 0x0031
	SchemeXMSS uint16 = 0x0032
)

// BlobHeader identifies the algorithm, parameter set, and key ID authenticated as AAD.
type BlobHeader struct {
	SchemeID uint16
	ParamID  uint32
	KeyID    [32]byte
}

func deriveWrapKey(out *[32]byte, wrapKey *[WrapKeySize]byte, schemeID uint16, keyID [32]byte) {
	xof := keccak.NewSHAKE256()
	xof.Write([]byte("gosuda.pqc.stateful.wrap.v1"))
	var s2 [2]byte
	binary.BigEndian.PutUint16(s2[:], schemeID)
	xof.Write(s2[:])
	xof.Write(keyID[:])
	xof.Write(wrapKey[:])
	xof.Read(out[:])
	xof.Zeroize()
}

// SealKeyBlob encrypts and authenticates stateful private key material under wrapKey,
// binding hdr.SchemeID, hdr.ParamID, and hdr.KeyID as AAD.
func SealKeyBlob(wrapKey []byte, hdr BlobHeader, plaintext []byte) ([]byte, error) {
	if len(wrapKey) != WrapKeySize || len(plaintext) == 0 {
		return nil, pqc.ErrInvalidInput
	}
	var wk [WrapKeySize]byte
	copy(wk[:], wrapKey)
	defer subtleext.Clear32(&wk)

	var subkey [32]byte
	deriveWrapKey(&subkey, &wk, hdr.SchemeID, hdr.KeyID)
	defer subtleext.Clear32(&subkey)

	blk, err := aes.NewCipher(subkey[:])
	if err != nil {
		return nil, err
	}
	gcm, err := cipher.NewGCM(blk)
	if err != nil {
		return nil, err
	}

	var nonce [12]byte
	_, _ = rand.Read(nonce[:])

	out := make([]byte, blobHeaderSize+len(plaintext)+blobTagSize)
	copy(out[:4], blobMagic)
	out[4] = blobVersion
	binary.BigEndian.PutUint16(out[5:7], hdr.SchemeID)
	binary.BigEndian.PutUint32(out[7:11], hdr.ParamID)
	copy(out[11:43], hdr.KeyID[:])
	copy(out[43:55], nonce[:])

	aad := out[:43]
	ct := gcm.Seal(out[blobHeaderSize:blobHeaderSize], nonce[:], plaintext, aad)
	if len(ct) != len(plaintext)+blobTagSize {
		return nil, pqc.ErrInvalidInput
	}
	return out, nil
}

// OpenKeyBlob authenticates and decrypts a GPQS sealed blob, verifying expectedScheme.
func OpenKeyBlob(blob, wrapKey []byte, expectedScheme uint16) (paramID uint32, keyID [32]byte, plaintext []byte, err error) {
	if len(wrapKey) != WrapKeySize {
		return 0, keyID, nil, pqc.ErrInvalidKey
	}
	if len(blob) < blobHeaderSize+blobTagSize+1 {
		return 0, keyID, nil, pqc.ErrOpenFailed
	}
	if string(blob[:4]) != blobMagic || blob[4] != blobVersion {
		return 0, keyID, nil, pqc.ErrOpenFailed
	}
	gotScheme := binary.BigEndian.Uint16(blob[5:7])
	if gotScheme != expectedScheme {
		return 0, keyID, nil, pqc.ErrSuiteMismatch
	}
	paramID = binary.BigEndian.Uint32(blob[7:11])
	copy(keyID[:], blob[11:43])
	nonce := blob[43:55]
	aad := blob[:43]

	var wk [WrapKeySize]byte
	copy(wk[:], wrapKey)
	defer subtleext.Clear32(&wk)

	var subkey [32]byte
	deriveWrapKey(&subkey, &wk, gotScheme, keyID)
	defer subtleext.Clear32(&subkey)

	blk, err := aes.NewCipher(subkey[:])
	if err != nil {
		return 0, keyID, nil, err
	}
	gcm, err := cipher.NewGCM(blk)
	if err != nil {
		return 0, keyID, nil, err
	}
	pt, err := gcm.Open(nil, nonce, blob[blobHeaderSize:], aad)
	if err != nil {
		return 0, keyID, nil, pqc.ErrOpenFailed
	}
	return paramID, keyID, pt, nil
}
