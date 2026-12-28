package fndsa

// Layer 1 Gobra-subset cleanroom FN-DSA parameter, layout, and codec verification core:
// Falcon-512/1024 parameter validation, key/signature/nonce layout bounds, 14-bit
// public-key pack/unpack canonical range proofs, and Golomb-Rice coefficient bounds.
// Free of imports, locks, syscalls, clear(), range loops, heap allocations, and floats.

const (
	fndsaID512  uint8 = 1
	fndsaID1024 uint8 = 2

	fndsaLogN512  uint8 = 9
	fndsaLogN1024 uint8 = 10

	fndsaDeg512  = 512
	fndsaDeg1024 = 1024

	fndsaPKSize512  = 897
	fndsaPKSize1024 = 1793

	fndsaSigSize512  = 666
	fndsaSigSize1024 = 1280

	fndsaSeedSizeCore  = 48
	fndsaNonceSizeCore = 40
	fndsaSigHeaderBase = 48 // 0x30
	fndsaMaxContextLen = 255
	fndsaQCore         = 12289
	fndsaMaxCompMag    = 2047
	fndsaMaxUnaryHi    = 16

	fndsaBeta2_512  uint64 = 34034726
	fndsaBeta2_1024 uint64 = 70265242
)

type fndsaParamSpec struct {
	id      uint8
	logn    uint8
	degree  int32
	pkSize  int32
	sigSize int32
	beta2   uint64
}

type fndsaSigLayout struct {
	headerByte byte
	nonceOff   int32
	nonceEnd   int32
	compOff    int32
	compLen    int32
	totalLen   int32
}

/*@
pure
decreases
@*/

func validFNDSA512Spec(spec fndsaParamSpec) bool {
	return spec.id == fndsaID512 && spec.logn == fndsaLogN512 && spec.degree == fndsaDeg512 &&
		spec.pkSize == fndsaPKSize512 && spec.sigSize == fndsaSigSize512 && spec.beta2 == fndsaBeta2_512
}

/*@
pure
decreases
@*/

func validFNDSA1024Spec(spec fndsaParamSpec) bool {
	return spec.id == fndsaID1024 && spec.logn == fndsaLogN1024 && spec.degree == fndsaDeg1024 &&
		spec.pkSize == fndsaPKSize1024 && spec.sigSize == fndsaSigSize1024 && spec.beta2 == fndsaBeta2_1024
}

/*@
pure
decreases
@*/

func validFNDSASpec(spec fndsaParamSpec) bool {
	return validFNDSA512Spec(spec) || validFNDSA1024Spec(spec)
}

/*@
pure
decreases
@*/

func validFNDSASeedLen(n int) bool {
	return n == fndsaSeedSizeCore
}

/*@
pure
decreases
@*/

func validFNDSAContextLen(n int) bool {
	return 0 <= n && n <= fndsaMaxContextLen
}

/*@
pure
decreases
@*/

func fndsaCoeffsCanonical4(c0, c1, c2, c3 int) bool {
	return 0 <= c0 && c0 < fndsaQCore && 0 <= c1 && c1 < fndsaQCore &&
		0 <= c2 && c2 < fndsaQCore && 0 <= c3 && c3 < fndsaQCore
}

/*@
pure
decreases
@*/

func fndsaValidCompRange(sign byte, loVal, hi int) bool {
	return (sign == 0 || sign == 1) && 0 <= loVal && loVal < 128 && 0 <= hi && hi <= fndsaMaxUnaryHi
}

/*@
requires true
ensures  ok == validFNDSASpec(spec)
ensures  ok ==> size == int(spec.pkSize) && size == 1 + (int(spec.degree)*14)/8
ensures  ok ==> (size == fndsaPKSize512 || size == fndsaPKSize1024)
ensures  !ok ==> size == 0
@*/

func computeFNDSAPublicKeySize(spec fndsaParamSpec) (size int, ok bool) {
	if !validFNDSASpec(spec) {
		return 0, false
	}
	return 1 + (int(spec.degree)*14)/8, true
}

/*@
requires true
ensures  ok == validFNDSASpec(spec)
ensures  ok ==> lay.headerByte == byte(fndsaSigHeaderBase) + byte(spec.logn)
ensures  ok ==> lay.nonceOff == 1 && lay.nonceEnd == 1 + fndsaNonceSizeCore
ensures  ok ==> lay.compOff == lay.nonceEnd && lay.compLen == spec.sigSize - lay.compOff
ensures  ok ==> lay.compLen > 0 && lay.compOff + lay.compLen == lay.totalLen && lay.totalLen == spec.sigSize
ensures  !ok ==> lay.totalLen == 0 && lay.compLen == 0
@*/

func computeFNDSASigLayout(spec fndsaParamSpec) (lay fndsaSigLayout, ok bool) {
	if !validFNDSASpec(spec) {
		return fndsaSigLayout{}, false
	}
	nonceEnd := int32(1 + fndsaNonceSizeCore)
	return fndsaSigLayout{
		headerByte: byte(fndsaSigHeaderBase) + byte(spec.logn),
		nonceOff:   1,
		nonceEnd:   nonceEnd,
		compOff:    nonceEnd,
		compLen:    spec.sigSize - nonceEnd,
		totalLen:   spec.sigSize,
	}, true
}

/*@
requires forall k int :: 0 <= k && k < len(sig) ==> acc(&sig[k], 1/4)
ensures  forall k int :: 0 <= k && k < len(sig) ==> acc(&sig[k], 1/4)
ensures  ok ==> validFNDSASpec(spec) && len(sig) == int(spec.sigSize) && sig[0] == byte(fndsaSigHeaderBase) + byte(spec.logn)
ensures  ok ==> compOff == 1 + fndsaNonceSizeCore && compLen == len(sig) - compOff && compLen > 0
ensures  !ok ==> compOff == 0 && compLen == 0
@*/

func validateFNDSASigHeader(spec fndsaParamSpec, sig []byte) (compOff, compLen int, ok bool) {
	lay, valid := computeFNDSASigLayout(spec)
	if !valid || len(sig) != int(lay.totalLen) {
		return 0, 0, false
	}
	if sig[0] != lay.headerByte {
		return 0, 0, false
	}
	return int(lay.compOff), int(lay.compLen), true
}

/*@
requires forall k int :: 0 <= k && k < len(encoded) ==> acc(&encoded[k], 1/4)
ensures  forall k int :: 0 <= k && k < len(encoded) ==> acc(&encoded[k], 1/4)
ensures  ok ==> validFNDSASpec(spec) && len(encoded) == int(spec.pkSize) && encoded[0] == byte(spec.logn)
@*/

func validateFNDSAPublicKeyHeader(spec fndsaParamSpec, encoded []byte) (ok bool) {
	pkSize, valid := computeFNDSAPublicKeySize(spec)
	if !valid || len(encoded) != pkSize {
		return false
	}
	return encoded[0] == byte(spec.logn)
}

/*@
requires true
ensures  ok == ((logn == fndsaLogN512 && hLen == fndsaDeg512 && rawLen == fndsaPKSize512) || (logn == fndsaLogN1024 && hLen == fndsaDeg1024 && rawLen == fndsaPKSize1024))
ensures  ok && logn == fndsaLogN512 ==> groups == 128 && hLen == 4*groups && rawLen == 1 + 7*groups
ensures  ok && logn == fndsaLogN1024 ==> groups == 256 && hLen == 4*groups && rawLen == 1 + 7*groups
ensures  !ok ==> groups == 0
@*/

func fndsaPKGroups(logn uint8, hLen, rawLen int) (groups int, ok bool) {
	if logn == fndsaLogN512 && hLen == fndsaDeg512 && rawLen == fndsaPKSize512 {
		return fndsaDeg512 / 4, true
	}
	if logn == fndsaLogN1024 && hLen == fndsaDeg1024 && rawLen == fndsaPKSize1024 {
		return fndsaDeg1024 / 4, true
	}
	return 0, false
}

/*@
requires forall k int :: 0 <= k && k < len(h) ==> acc(&h[k], 1/4)
requires forall k int :: 0 <= k && k < len(dst) ==> acc(&dst[k])
ensures  forall k int :: 0 <= k && k < len(h) ==> acc(&h[k], 1/4)
ensures  forall k int :: 0 <= k && k < len(dst) ==> acc(&dst[k])
ensures  ok ==> (logn == fndsaLogN512 && len(h) == fndsaDeg512 && len(dst) == fndsaPKSize512) || (logn == fndsaLogN1024 && len(h) == fndsaDeg1024 && len(dst) == fndsaPKSize1024)
ensures  ok ==> dst[0] == byte(logn)
@*/

func fndsaPackPK14BitVerified(h []uint16, logn uint8, dst []byte) (ok bool) {
	groups, okG := fndsaPKGroups(logn, len(h), len(dst))
	if !okG {
		return false
	}
	dst[0] = byte(logn)
	//@ invariant 0 <= g && g <= groups && (groups == 128 || groups == 256)
	//@ invariant len(h) == 4*groups && len(dst) == 1 + 7*groups
	//@ invariant (logn == fndsaLogN512 && groups == 128) || (logn == fndsaLogN1024 && groups == 256)
	//@ invariant forall k int :: 0 <= k && k < len(h) ==> acc(&h[k], 1/4)
	//@ invariant forall k int :: 0 <= k && k < len(dst) ==> acc(&dst[k])
	//@ invariant dst[0] == byte(logn)
	for g := 0; g < groups; {
		c0 := int(h[4*g])
		c1 := int(h[4*g+1])
		c2 := int(h[4*g+2])
		c3 := int(h[4*g+3])
		if !fndsaCoeffsCanonical4(c0, c1, c2, c3) {
			return false
		}
		p := 1 + 7*g
		dst[p] = byte(c0 / 64)               //nolint:gosec // c0 < Q => <= 192
		dst[p+1] = byte((c0%64)*4 + c1/4096) //nolint:gosec // bounded <= 255
		dst[p+2] = byte((c1 / 16) % 256)
		dst[p+3] = byte((c1%16)*16 + c2/1024) //nolint:gosec // bounded <= 255
		dst[p+4] = byte((c2 / 4) % 256)
		dst[p+5] = byte((c2%4)*64 + c3/256) //nolint:gosec // bounded <= 255
		dst[p+6] = byte(c3 % 256)           //nolint:gosec // modulo 256
		g++
	}
	return true
}

/*@
requires forall k int :: 0 <= k && k < len(encoded) ==> acc(&encoded[k], 1/4)
requires forall k int :: 0 <= k && k < len(dst) ==> acc(&dst[k])
ensures  forall k int :: 0 <= k && k < len(encoded) ==> acc(&encoded[k], 1/4)
ensures  forall k int :: 0 <= k && k < len(dst) ==> acc(&dst[k])
ensures  ok ==> (logn == fndsaLogN512 && len(dst) == fndsaDeg512 && len(encoded) == fndsaPKSize512) || (logn == fndsaLogN1024 && len(dst) == fndsaDeg1024 && len(encoded) == fndsaPKSize1024)
ensures  ok ==> encoded[0] == byte(logn)
ensures  ok ==> forall k int :: 0 <= k && k < len(dst) ==> 0 <= dst[k] && dst[k] < fndsaQCore
@*/

func fndsaUnpackPK14BitVerified(encoded []byte, logn uint8, dst []uint16) (ok bool) {
	groups, okG := fndsaPKGroups(logn, len(dst), len(encoded))
	if !okG || encoded[0] != byte(logn) {
		return false
	}
	//@ invariant 0 <= g && g <= groups && (groups == 128 || groups == 256)
	//@ invariant len(dst) == 4*groups && len(encoded) == 1 + 7*groups
	//@ invariant (logn == fndsaLogN512 && groups == 128) || (logn == fndsaLogN1024 && groups == 256)
	//@ invariant forall k int :: 0 <= k && k < len(encoded) ==> acc(&encoded[k], 1/4)
	//@ invariant encoded[0] == byte(logn)
	//@ invariant forall k int :: 0 <= k && k < len(dst) ==> acc(&dst[k])
	//@ invariant forall k int :: 0 <= k && k < 4*g ==> 0 <= dst[k] && dst[k] < fndsaQCore
	for g := 0; g < groups; {
		p := 1 + 7*g
		b0 := int(encoded[p])
		b1 := int(encoded[p+1])
		b2 := int(encoded[p+2])
		b3 := int(encoded[p+3])
		b4 := int(encoded[p+4])
		b5 := int(encoded[p+5])
		b6 := int(encoded[p+6])
		c0 := b0*64 + b1/4
		c1 := (b1%4)*4096 + b2*16 + b3/16
		c2 := (b3%16)*1024 + b4*4 + b5/64
		c3 := (b5%64)*256 + b6
		if !fndsaCoeffsCanonical4(c0, c1, c2, c3) {
			return false
		}
		dst[4*g] = uint16(c0)   //nolint:gosec // c0 in [0, Q-1]
		dst[4*g+1] = uint16(c1) //nolint:gosec // c1 in [0, Q-1]
		dst[4*g+2] = uint16(c2) //nolint:gosec // c2 in [0, Q-1]
		dst[4*g+3] = uint16(c3) //nolint:gosec // c3 in [0, Q-1]
		g++
	}
	return true
}

/*@
requires true
ensures  ok ==> fndsaValidCompRange(sign, loVal, hi)
ensures  ok ==> -fndsaMaxCompMag <= val && val <= fndsaMaxCompMag
ensures  ok && sign == 1 ==> val < 0
ensures  ok && sign == 0 ==> val >= 0
ensures  !ok ==> val == 0
@*/

func fndsaValidCompCoeff(sign byte, loVal, hi int) (val int16, ok bool) {
	if !fndsaValidCompRange(sign, loVal, hi) {
		return int16(0), false
	}
	mag := hi*128 + loVal
	if (sign == 1 && mag == 0) || mag > fndsaMaxCompMag {
		return int16(0), false
	}
	if sign == 1 {
		return int16(-mag), true //nolint:gosec // mag in [1, 2047]
	}
	return int16(mag), true //nolint:gosec // mag in [0, 2047]
}

/*@
requires true
ensures  ok == (0 <= bitPos && bitPos < maxBits && maxBits%8 == 0)
ensures  ok ==> 0 <= byteIdx && byteIdx < maxBits/8 && 0 <= bitShift && bitShift <= 7
ensures  !ok ==> byteIdx == 0 && bitShift == 0
@*/

func fndsaBitPosInBounds(bitPos, maxBits int) (byteIdx, bitShift int, ok bool) {
	if bitPos < 0 || maxBits <= 0 || bitPos >= maxBits || maxBits%8 != 0 {
		return 0, 0, false
	}
	return bitPos / 8, 7 - (bitPos % 8), true
}
