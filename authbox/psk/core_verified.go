package psk

// Layer 1 Gobra-subset pure core for authbox/psk:
// PSK validation, suite metadata lookup, GPQK serialization length bounds,
// Seal/Open precondition enforcement, header/body/transcript/nonce layout bounds,
// and exact PSK byte-copy helpers.
// Free of imports, locks, syscalls, clear(), range loops, and heap allocations.

const (
	pskCoreSize               = 32
	pskCoreFixedHeaderSize    = 9
	pskCoreKeyHeaderSize      = 8
	pskCoreTranscriptHashSize = 32
	pskCoreMaxEncOrSaltSize   = 65536
	pskCoreMaxOutAlloc        = 2147483647

	pskCoreKindAuthBoxPSK uint8 = 0x07
	pskCoreKeyKindPSK     uint8 = 0x08
	pskCoreKeyKindRecipPK uint8 = 0x09
	pskCoreKeyKindRecipSK uint8 = 0x0A

	pskCoreSuiteX448AEGIS  uint16 = 0x0291
	pskCoreSuiteP384AESGCM uint16 = 0x0292

	pskCoreX448EncSize   = 1656
	pskCoreP384EncSize   = 1713
	pskCoreAEGISTagSize  = 32
	pskCoreAESGCMTagSize = 48

	pskCoreErrOK            uint8 = 0
	pskCoreErrInvalidKey    uint8 = 1
	pskCoreErrKeyDestroyed  uint8 = 2
	pskCoreErrSuiteMismatch uint8 = 3
	pskCoreErrInvalidInput  uint8 = 4
	pskCoreErrOpenFailed    uint8 = 5
)

// pskSuiteMeta holds verified wire-layout parameters for an authbox/psk suite.
type pskSuiteMeta struct {
	SuiteID       uint16
	SingleKind    uint8
	StageCount    int
	EncOrSaltSize int
	TagSize       int
}

// pskSealCheck groups scalar Seal validation inputs.
type pskSealCheck struct {
	RecipSuiteID uint16
	RecipValid   bool
	PSKSuiteID   uint16
	PSKValid     bool
	PSKDestroyed bool
	PSKIDLen     int
}

// pskOpenCheck groups scalar Open validation inputs.
type pskOpenCheck struct {
	RecipSuiteID   uint16
	RecipValid     bool
	RecipDestroyed bool
	PSKSuiteID     uint16
	PSKValid       bool
	PSKIDLen       int
}

/*@
pure
decreases
@*/

func isBuiltInPSKSuiteIDCore(id uint16) bool {
	return id == pskCoreSuiteX448AEGIS || id == pskCoreSuiteP384AESGCM
}

/*@
pure
decreases
@*/

func validPSKRawLenCore(rawLen int) bool {
	return rawLen == pskCoreSize
}

/*@
pure
decreases
@*/

func validPSKSuiteMetaCore(m pskSuiteMeta) bool {
	return m.SuiteID != 0 &&
		m.SingleKind == pskCoreKindAuthBoxPSK &&
		m.StageCount > 0 &&
		0 < m.EncOrSaltSize && m.EncOrSaltSize <= pskCoreMaxEncOrSaltSize &&
		(m.TagSize == pskCoreAEGISTagSize || m.TagSize == pskCoreAESGCMTagSize)
}

/*@
requires true
ensures  ok == isBuiltInPSKSuiteIDCore(id)
ensures  ok ==> (validPSKSuiteMetaCore(m) && m.SuiteID == id)
ensures  id == pskCoreSuiteX448AEGIS ==> (ok && m.EncOrSaltSize == pskCoreX448EncSize && m.TagSize == pskCoreAEGISTagSize)
ensures  id == pskCoreSuiteP384AESGCM ==> (ok && m.EncOrSaltSize == pskCoreP384EncSize && m.TagSize == pskCoreAESGCMTagSize)
ensures  !ok ==> (m.SuiteID == 0 && m.EncOrSaltSize == 0 && m.TagSize == 0)
@*/

func lookupBuiltInPSKSuiteCore(id uint16) (m pskSuiteMeta, ok bool) {
	if id == pskCoreSuiteX448AEGIS {
		return pskSuiteMeta{
			SuiteID:       id,
			SingleKind:    pskCoreKindAuthBoxPSK,
			StageCount:    2,
			EncOrSaltSize: pskCoreX448EncSize,
			TagSize:       pskCoreAEGISTagSize,
		}, true
	}
	if id == pskCoreSuiteP384AESGCM {
		return pskSuiteMeta{
			SuiteID:       id,
			SingleKind:    pskCoreKindAuthBoxPSK,
			StageCount:    2,
			EncOrSaltSize: pskCoreP384EncSize,
			TagSize:       pskCoreAESGCMTagSize,
		}, true
	}
	return pskSuiteMeta{}, false
}

/*@
requires true
ensures  ok == validPSKSuiteMetaCore(m)
ensures  ok ==> (headerLen == pskCoreFixedHeaderSize + m.EncOrSaltSize && overhead == headerLen + m.TagSize && pskCoreFixedHeaderSize < headerLen && headerLen < overhead)
ensures  !ok ==> (headerLen == 0 && overhead == 0)
@*/

func computePSKSealOverheadCore(m pskSuiteMeta) (headerLen int, overhead int, ok bool) {
	if !validPSKSuiteMetaCore(m) {
		return 0, 0, false
	}
	headerLen = pskCoreFixedHeaderSize + m.EncOrSaltSize
	overhead = headerLen + m.TagSize
	return headerLen, overhead, true
}

/*@
requires acc(dst)
requires forall k int :: 0 <= k && k < len(src) ==> acc(&src[k], 1/8)
ensures  acc(dst)
ensures  forall k int :: 0 <= k && k < len(src) ==> acc(&src[k], 1/8)
ensures  ok == (len(src) == pskCoreSize)
ensures  ok ==> forall k int :: 0 <= k && k < pskCoreSize ==> dst[k] == src[k]
@*/

func copyPSKBytesCore(dst *[pskCoreSize]byte, src []byte) (ok bool) {
	if len(src) != pskCoreSize {
		return false
	}
	//@ invariant 0 <= i && i <= pskCoreSize && acc(dst)
	//@ invariant forall k int :: 0 <= k && k < len(src) ==> acc(&src[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < i ==> dst[k] == src[k]
	for i := 0; i < pskCoreSize; {
		dst[i] = src[i]
		i++
	}
	return true
}

/*@
requires forall k int :: 0 <= k && k < len(dst) ==> acc(&dst[k])
requires acc(src, 1/8)
ensures  forall k int :: 0 <= k && k < len(dst) ==> acc(&dst[k])
ensures  acc(src, 1/8)
ensures  ok == (len(dst) == pskCoreSize)
ensures  ok ==> forall k int :: 0 <= k && k < pskCoreSize ==> dst[k] == src[k]
@*/

func copyPSKToSliceCore(dst []byte, src *[pskCoreSize]byte) (ok bool) {
	if len(dst) != pskCoreSize {
		return false
	}
	//@ invariant 0 <= i && i <= pskCoreSize && acc(src, 1/8)
	//@ invariant forall k int :: 0 <= k && k < len(dst) ==> acc(&dst[k])
	//@ invariant forall k int :: 0 <= k && k < i ==> dst[k] == src[k]
	for i := 0; i < pskCoreSize; {
		dst[i] = src[i]
		i++
	}
	return true
}

/*@
requires true
ensures  (!inp.RecipValid || !inp.PSKValid) ==> (!ok && errCode == pskCoreErrInvalidKey)
ensures  (inp.RecipValid && inp.PSKValid && inp.PSKDestroyed) ==> (!ok && errCode == pskCoreErrKeyDestroyed)
ensures  (inp.RecipValid && inp.PSKValid && !inp.PSKDestroyed && inp.RecipSuiteID != inp.PSKSuiteID) ==> (!ok && errCode == pskCoreErrSuiteMismatch)
ensures  (inp.RecipValid && inp.PSKValid && !inp.PSKDestroyed && inp.RecipSuiteID == inp.PSKSuiteID && inp.PSKIDLen <= 0) ==> (!ok && errCode == pskCoreErrInvalidInput)
ensures  ok ==> (inp.RecipValid && inp.PSKValid && !inp.PSKDestroyed && inp.RecipSuiteID == inp.PSKSuiteID && inp.PSKIDLen > 0 && errCode == pskCoreErrOK)
@*/

func validatePSKSealPrecondsCore(inp pskSealCheck) (errCode uint8, ok bool) {
	if !inp.RecipValid || !inp.PSKValid {
		return pskCoreErrInvalidKey, false
	}
	if inp.PSKDestroyed {
		return pskCoreErrKeyDestroyed, false
	}
	if inp.RecipSuiteID != inp.PSKSuiteID {
		return pskCoreErrSuiteMismatch, false
	}
	if inp.PSKIDLen <= 0 {
		return pskCoreErrInvalidInput, false
	}
	return pskCoreErrOK, true
}

/*@
requires true
ensures  !inp.RecipValid ==> (!ok && errCode == pskCoreErrInvalidKey)
ensures  (inp.RecipValid && inp.RecipDestroyed) ==> (!ok && errCode == pskCoreErrKeyDestroyed)
ensures  (inp.RecipValid && !inp.RecipDestroyed && !inp.PSKValid) ==> (!ok && errCode == pskCoreErrInvalidKey)
ensures  (inp.RecipValid && !inp.RecipDestroyed && inp.PSKValid && inp.RecipSuiteID != inp.PSKSuiteID) ==> (!ok && errCode == pskCoreErrSuiteMismatch)
ensures  (inp.RecipValid && !inp.RecipDestroyed && inp.PSKValid && inp.RecipSuiteID == inp.PSKSuiteID && inp.PSKIDLen <= 0) ==> (!ok && errCode == pskCoreErrInvalidInput)
ensures  ok ==> (inp.RecipValid && !inp.RecipDestroyed && inp.PSKValid && inp.RecipSuiteID == inp.PSKSuiteID && inp.PSKIDLen > 0 && errCode == pskCoreErrOK)
@*/

func validatePSKOpenPrecondsCore(inp pskOpenCheck) (errCode uint8, ok bool) {
	if !inp.RecipValid {
		return pskCoreErrInvalidKey, false
	}
	if inp.RecipDestroyed {
		return pskCoreErrKeyDestroyed, false
	}
	if !inp.PSKValid {
		return pskCoreErrInvalidKey, false
	}
	if inp.RecipSuiteID != inp.PSKSuiteID {
		return pskCoreErrSuiteMismatch, false
	}
	if inp.PSKIDLen <= 0 {
		return pskCoreErrInvalidInput, false
	}
	return pskCoreErrOK, true
}

/*@
requires true
ensures  ok ==> (validPSKSuiteMetaCore(m) && headerLen == pskCoreFixedHeaderSize + m.EncOrSaltSize && pskCoreFixedHeaderSize < headerLen && headerLen + bodyLen == ctLen && bodyLen >= m.TagSize)
ensures  !ok ==> (headerLen == 0 && bodyLen == 0)
@*/

func validatePSKOpenBoundsCore(m pskSuiteMeta, ctLen int) (headerLen int, bodyLen int, ok bool) {
	hdrLen, overhead, valid := computePSKSealOverheadCore(m)
	if !valid || ctLen < overhead {
		return 0, 0, false
	}
	return hdrLen, ctLen - hdrLen, true
}

/*@
requires true
ensures  ok ==> (headerLen == pskCoreFixedHeaderSize + encLen && totalCap == headerLen + ptLen + tagSize && pskCoreFixedHeaderSize < headerLen && headerLen <= totalCap && totalCap <= pskCoreMaxOutAlloc)
ensures  !ok ==> (headerLen == 0 && totalCap == 0)
@*/

func computePSKSealOutLayoutCore(encLen int, ptLen int, tagSize int) (headerLen int, totalCap int, ok bool) {
	if encLen <= 0 || encLen > pskCoreMaxEncOrSaltSize || ptLen < 0 {
		return 0, 0, false
	}
	if tagSize != pskCoreAEGISTagSize && tagSize != pskCoreAESGCMTagSize {
		return 0, 0, false
	}
	hdrLen := pskCoreFixedHeaderSize + encLen
	if ptLen > pskCoreMaxOutAlloc-hdrLen-tagSize {
		return 0, 0, false
	}
	return hdrLen, hdrLen + ptLen + tagSize, true
}

/*@
requires true
ensures  ok == (expectedEncLen > 0 && expectedEncLen <= pskCoreMaxEncOrSaltSize && encLen == expectedEncLen && (demNonceLen == 12 || demNonceLen == 24 || demNonceLen == 32) && transcriptLen == pskCoreTranscriptHashSize)
@*/

func validatePSKDerivedMaterialCore(encLen int, expectedEncLen int, demNonceLen int, transcriptLen int) (ok bool) {
	if expectedEncLen <= 0 || expectedEncLen > pskCoreMaxEncOrSaltSize || encLen != expectedEncLen {
		return false
	}
	if demNonceLen != 12 && demNonceLen != 24 && demNonceLen != 32 {
		return false
	}
	return transcriptLen == pskCoreTranscriptHashSize
}

/*@
requires true
ensures  (keyKind == pskCoreKeyKindPSK || keyKind == pskCoreKeyKindRecipSK) ==> (ok == (payloadLen == pskCoreSize))
ensures  keyKind == pskCoreKeyKindRecipPK ==> (ok == (0 < payloadLen && payloadLen <= pskCoreMaxEncOrSaltSize))
ensures  ok ==> totalLen == pskCoreKeyHeaderSize + payloadLen
ensures  !ok ==> totalLen == 0
@*/

func validateGPQKPayloadLenCore(keyKind uint8, payloadLen int) (totalLen int, ok bool) {
	if keyKind == pskCoreKeyKindPSK || keyKind == pskCoreKeyKindRecipSK {
		if payloadLen != pskCoreSize {
			return 0, false
		}
		return pskCoreKeyHeaderSize + payloadLen, true
	}
	if keyKind == pskCoreKeyKindRecipPK {
		if payloadLen <= 0 || payloadLen > pskCoreMaxEncOrSaltSize {
			return 0, false
		}
		return pskCoreKeyHeaderSize + payloadLen, true
	}
	return 0, false
}
