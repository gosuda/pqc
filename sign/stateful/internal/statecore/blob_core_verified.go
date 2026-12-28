package statecore

// Layer 1 Gobra-verified GPQS sealed-key blob framing, magic/version/scheme validation,
// header encoding/decoding, and offset/length bounds core.
// Free of imports, locks, syscalls, clear(), range loops, and heap allocations.

const (
	blobMagic0 byte = 'G'
	blobMagic1 byte = 'P'
	blobMagic2 byte = 'Q'
	blobMagic3 byte = 'S'

	blobVersion byte = 0x01

	blobKeyIDOff  = 11
	blobKeyIDSize = 32
	blobAADSize   = 43
	blobNonceOff  = 43
	blobNonceSize = 12
	// blobHeaderSize = Magic(4) + Version(1) + SchemeID(2) + ParamID(4) + KeyID(32) + Nonce(12) = 55 bytes.
	blobHeaderSize   = 4 + 1 + 2 + 4 + 32 + 12
	blobTagSize      = 16
	blobMinTotalSize = blobHeaderSize + blobTagSize + 1
	blobMaxPTSize    = 1 << 20

	// WrapKeySize is the 32-byte key-wrapping key length required for sealed stateful private keys.
	WrapKeySize = 32

	blobErrOK            uint8 = 0
	blobErrInvalidInput  uint8 = 1
	blobErrInvalidKey    uint8 = 2
	blobErrOpenFailed    uint8 = 3
	blobErrSuiteMismatch uint8 = 4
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

/*@
pure
decreases
@*/

func validBlobSchemeCore(schemeID uint16) bool {
	return schemeID == SchemeLMS || schemeID == SchemeXMSS
}

/*@
pure
decreases
@*/

func validWrapKeyLenCore(n int) bool {
	return n == WrapKeySize
}

/*@
requires true
ensures  errCode == blobErrOK ==> (validWrapKeyLenCore(wrapKeyLen) && validBlobSchemeCore(schemeID) && 0 < ptLen && ptLen <= blobMaxPTSize)
ensures  errCode == blobErrOK ==> (aadEnd == blobAADSize && ctOff == blobHeaderSize && ctLen == ptLen+blobTagSize && totalLen == blobHeaderSize+ctLen && totalLen >= blobMinTotalSize)
ensures  errCode != blobErrOK ==> (errCode == blobErrInvalidInput && totalLen == 0 && aadEnd == 0 && ctOff == 0 && ctLen == 0)
@*/

func computeBlobSealLayoutCore(wrapKeyLen, ptLen int, schemeID uint16) (totalLen, aadEnd, ctOff, ctLen int, errCode uint8) {
	if !validWrapKeyLenCore(wrapKeyLen) || !validBlobSchemeCore(schemeID) {
		return 0, 0, 0, 0, blobErrInvalidInput
	}
	if ptLen <= 0 || ptLen > blobMaxPTSize {
		return 0, 0, 0, 0, blobErrInvalidInput
	}
	ctLen = ptLen + blobTagSize
	totalLen = blobHeaderSize + ctLen
	return totalLen, blobAADSize, blobHeaderSize, ctLen, blobErrOK
}

/*@
requires acc(dst)
requires forall i int :: 0 <= i && i < len(src) ==> acc(&src[i], 1/8)
ensures  acc(dst)
ensures  forall i int :: 0 <= i && i < len(src) ==> acc(&src[i], 1/8)
ensures  ok == validWrapKeyLenCore(len(src))
ensures  ok ==> forall k int :: 0 <= k && k < WrapKeySize ==> dst[k] == src[k]
@*/

func copyWrapKeyCore(dst *[WrapKeySize]byte, src []byte) (ok bool) {
	if !validWrapKeyLenCore(len(src)) {
		return false
	}
	//@ invariant 0 <= i && i <= WrapKeySize && acc(dst)
	//@ invariant forall k int :: 0 <= k && k < len(src) ==> acc(&src[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < i ==> dst[k] == src[k]
	for i := 0; i < WrapKeySize; {
		dst[i] = src[i]
		i++
	}
	return true
}

/*@
requires true
ensures  int(out[0])*256+int(out[1]) == int(schemeID)
@*/

func encodeSchemeIDBECore(schemeID uint16) (out [2]byte) {
	out[0] = byte(schemeID / 256) //nolint:gosec // high byte in [0, 255]
	out[1] = byte(schemeID % 256)
	return out
}

/*@
requires forall i int :: 0 <= i && i < len(dst) ==> acc(&dst[i])
requires acc(nonce, 1/8)
ensures  forall i int :: 0 <= i && i < len(dst) ==> acc(&dst[i])
ensures  acc(nonce, 1/8)
ensures  ok == (len(dst) >= blobHeaderSize)
ensures  ok ==> (dst[0] == blobMagic0 && dst[1] == blobMagic1 && dst[2] == blobMagic2 && dst[3] == blobMagic3 && dst[4] == blobVersion)
ensures  ok ==> (int(dst[5])*256+int(dst[6]) == int(hdr.SchemeID))
ensures  ok ==> (int(dst[7])*16777216+int(dst[8])*65536+int(dst[9])*256+int(dst[10]) == int(hdr.ParamID))
ensures  ok ==> (forall k int :: 0 <= k && k < blobKeyIDSize ==> dst[blobKeyIDOff+k] == hdr.KeyID[k])
ensures  ok ==> (forall k int :: 0 <= k && k < blobNonceSize ==> dst[blobNonceOff+k] == nonce[k])
@*/

func encodeBlobHeaderCore(dst []byte, hdr BlobHeader, nonce *[blobNonceSize]byte) (ok bool) {
	if len(dst) < blobHeaderSize {
		return false
	}
	dst[0] = blobMagic0
	dst[1] = blobMagic1
	dst[2] = blobMagic2
	dst[3] = blobMagic3
	dst[4] = blobVersion
	dst[5] = byte(hdr.SchemeID / 256) //nolint:gosec // high byte in [0, 255]
	dst[6] = byte(hdr.SchemeID % 256)
	p0 := hdr.ParamID / 16777216
	rem1 := hdr.ParamID % 16777216
	p1 := rem1 / 65536
	rem2 := rem1 % 65536
	p2 := rem2 / 256
	p3 := rem2 % 256
	dst[7] = byte(p0) //nolint:gosec // byte in [0, 255]
	dst[8] = byte(p1)
	dst[9] = byte(p2)
	dst[10] = byte(p3)

	//@ invariant 0 <= i && i <= blobKeyIDSize && len(dst) >= blobHeaderSize
	//@ invariant forall j int :: 0 <= j && j < len(dst) ==> acc(&dst[j])
	//@ invariant dst[0] == blobMagic0 && dst[1] == blobMagic1 && dst[2] == blobMagic2 && dst[3] == blobMagic3 && dst[4] == blobVersion
	//@ invariant int(dst[5])*256+int(dst[6]) == int(hdr.SchemeID)
	//@ invariant int(dst[7])*16777216+int(dst[8])*65536+int(dst[9])*256+int(dst[10]) == int(hdr.ParamID)
	//@ invariant forall k int :: 0 <= k && k < i ==> dst[blobKeyIDOff+k] == hdr.KeyID[k]
	for i := 0; i < blobKeyIDSize; {
		dst[blobKeyIDOff+i] = hdr.KeyID[i]
		i++
	}
	//@ invariant 0 <= i && i <= blobNonceSize && len(dst) >= blobHeaderSize && acc(nonce, 1/8)
	//@ invariant forall j int :: 0 <= j && j < len(dst) ==> acc(&dst[j])
	//@ invariant dst[0] == blobMagic0 && dst[1] == blobMagic1 && dst[2] == blobMagic2 && dst[3] == blobMagic3 && dst[4] == blobVersion
	//@ invariant int(dst[5])*256+int(dst[6]) == int(hdr.SchemeID)
	//@ invariant int(dst[7])*16777216+int(dst[8])*65536+int(dst[9])*256+int(dst[10]) == int(hdr.ParamID)
	//@ invariant forall k int :: 0 <= k && k < blobKeyIDSize ==> dst[blobKeyIDOff+k] == hdr.KeyID[k]
	//@ invariant forall k int :: 0 <= k && k < i ==> dst[blobNonceOff+k] == nonce[k]
	for i := 0; i < blobNonceSize; {
		dst[blobNonceOff+i] = nonce[i]
		i++
	}
	return true
}

/*@
requires forall i int :: 0 <= i && i < len(blob) ==> acc(&blob[i], 1/8)
ensures  forall i int :: 0 <= i && i < len(blob) ==> acc(&blob[i], 1/8)
ensures  ok == (len(blob) >= 5 && blob[0] == blobMagic0 && blob[1] == blobMagic1 && blob[2] == blobMagic2 && blob[3] == blobMagic3 && blob[4] == blobVersion)
@*/

func hasBlobMagicAndVersionCore(blob []byte) (ok bool) {
	if len(blob) < 5 {
		return false
	}
	if blob[0] != blobMagic0 || blob[1] != blobMagic1 {
		return false
	}
	if blob[2] != blobMagic2 || blob[3] != blobMagic3 {
		return false
	}
	return blob[4] == blobVersion
}

/*@
requires forall i int :: 0 <= i && i < len(blob) ==> acc(&blob[i], 1/8)
requires acc(keyIDOut)
ensures  forall i int :: 0 <= i && i < len(blob) ==> acc(&blob[i], 1/8)
ensures  acc(keyIDOut)
ensures  errCode == blobErrOK ==> (validWrapKeyLenCore(wrapKeyLen) && len(blob) >= blobMinTotalSize)
ensures  errCode == blobErrOK ==> (blob[0] == blobMagic0 && blob[1] == blobMagic1 && blob[2] == blobMagic2 && blob[3] == blobMagic3 && blob[4] == blobVersion)
ensures  errCode == blobErrOK ==> (int(blob[5])*256+int(blob[6]) == int(expectedScheme))
ensures  errCode == blobErrOK ==> (int(paramID) == int(blob[7])*16777216+int(blob[8])*65536+int(blob[9])*256+int(blob[10]))
ensures  errCode == blobErrOK ==> (aadEnd == blobAADSize && nonceOff == blobNonceOff && nonceEnd == blobHeaderSize && ctOff == blobHeaderSize && ctOff+blobTagSize < len(blob))
ensures  errCode == blobErrOK ==> (forall k int :: 0 <= k && k < blobKeyIDSize ==> keyIDOut[k] == blob[blobKeyIDOff+k])
ensures  errCode != blobErrOK ==> (paramID == 0 && aadEnd == 0 && nonceOff == 0 && nonceEnd == 0 && ctOff == 0)
@*/

func parseBlobHeaderCore(blob []byte, wrapKeyLen int, expectedScheme uint16, keyIDOut *[blobKeyIDSize]byte) (paramID uint32, aadEnd, nonceOff, nonceEnd, ctOff int, errCode uint8) {
	if !validWrapKeyLenCore(wrapKeyLen) {
		return uint32(0), 0, 0, 0, 0, blobErrInvalidKey
	}
	if len(blob) < blobMinTotalSize || !hasBlobMagicAndVersionCore(blob) {
		return uint32(0), 0, 0, 0, 0, blobErrOpenFailed
	}
	gotScheme := uint16(blob[5])*256 + uint16(blob[6])
	if gotScheme != expectedScheme {
		return uint32(0), 0, 0, 0, 0, blobErrSuiteMismatch
	}
	paramID = uint32(blob[7])*16777216 + uint32(blob[8])*65536 + uint32(blob[9])*256 + uint32(blob[10])
	//@ invariant 0 <= i && i <= blobKeyIDSize && len(blob) >= blobMinTotalSize && acc(keyIDOut)
	//@ invariant forall j int :: 0 <= j && j < len(blob) ==> acc(&blob[j], 1/8)
	//@ invariant blob[0] == blobMagic0 && blob[1] == blobMagic1 && blob[2] == blobMagic2 && blob[3] == blobMagic3 && blob[4] == blobVersion
	//@ invariant int(blob[5])*256+int(blob[6]) == int(expectedScheme)
	//@ invariant int(paramID) == int(blob[7])*16777216+int(blob[8])*65536+int(blob[9])*256+int(blob[10])
	//@ invariant forall k int :: 0 <= k && k < i ==> keyIDOut[k] == blob[blobKeyIDOff+k]
	for i := 0; i < blobKeyIDSize; {
		keyIDOut[i] = blob[blobKeyIDOff+i]
		i++
	}
	return paramID, blobAADSize, blobNonceOff, blobHeaderSize, blobHeaderSize, blobErrOK
}
