package ed448

import "gosuda.org/pqc/internal/kernels"

// Layer 1 Gobra-subset cleanroom RFC 8032 Ed448 core:
// key/scalar/signature/context length validation, RFC 8032 point top-byte and
// sign-zero checks, small-order point rejection gates, constant-time scalar
// clamping via pqctv-verified kernels, radix-56 limb/carry canonical bounds,
// signed comb geometry, and 4-bit window schedule/nibble indexing. Free of
// locks, syscalls, clear(), range loops, and heap allocations.

const (
	// SeedSize is the length in bytes of an Ed448 private key seed.
	SeedSize = 57
	// PublicKeySize is the length in bytes of an Ed448 public key.
	PublicKeySize = 57
	// PrivateKeySize is the length in bytes of an expanded Ed448 private key (seed || pub).
	PrivateKeySize = 114
	// SignatureSize is the length in bytes of an Ed448 signature (R || S).
	SignatureSize = 114

	ed448MaxContextLen = 255
	ed448Limbs         = 8
	ed448ScalarLimbs   = 7

	ed448Radix56Base uint64 = 72057594037927936 // 2^56
	ed448Radix56Mask uint64 = 72057594037927935 // 2^56 - 1

	combV         = 4
	combW         = 4
	combE         = 28
	combD         = combE * combV // 112
	combTableSize = 8
)

type ed448WindowSchedule struct {
	nextWindow int32
	remaining  int32
}

type ed448VerifyGate struct {
	ctxLen      int32
	phFlag      byte
	aDecoded    bool
	aSmallOrder bool
	rDecoded    bool
	rSmallOrder bool
	sCanonical  bool
}

/*@
pure
decreases
@*/

func validEd448ContextLen(n int) bool {
	return 0 <= n && n <= ed448MaxContextLen
}

/*@
pure
decreases
@*/

func validEd448PHFlag(phFlag byte) bool {
	return phFlag == 0 || phFlag == 1
}

/*@
pure
decreases
@*/

func validEd448KeySigLens(seedLen, pkLen, skLen, sigLen int) bool {
	return seedLen == SeedSize && pkLen == PublicKeySize && skLen == PrivateKeySize && sigLen == SignatureSize
}

/*@
requires true
ensures  ok == (topByte == 0 || topByte == 128)
ensures  ok && topByte == 0 ==> xSign == 0
ensures  ok && topByte == 128 ==> xSign == 1
ensures  !ok ==> xSign == 0
@*/

func ed448CheckPointTopByte(topByte byte) (xSign uint8, ok bool) {
	if topByte == 0 {
		return 0, true
	}
	if topByte == 128 {
		return 1, true
	}
	return 0, false
}

/*@
requires true
ensures  ok == ((xSign == 0 || xSign == 1) && !(xIsZero && xSign == 1))
@*/

func ed448DecodeXSignValid(xIsZero bool, xSign uint8) (ok bool) {
	if xSign != 0 && xSign != 1 {
		return false
	}
	return !(xIsZero && xSign == 1)
}

/*@
requires true
ensures  ok == (decoded && !isSmallOrder)
ensures  isSmallOrder ==> !ok
ensures  !decoded ==> !ok
@*/

func ed448PointAccepted(decoded, isSmallOrder bool) (ok bool) {
	return decoded && !isSmallOrder
}

/*@
requires true
ensures  ok == (validEd448ContextLen(int(g.ctxLen)) && validEd448PHFlag(g.phFlag) && g.aDecoded && !g.aSmallOrder && g.rDecoded && !g.rSmallOrder && g.sCanonical)
ensures  (g.aSmallOrder || g.rSmallOrder || !g.sCanonical) ==> !ok
@*/

func ed448VerifyGateAccepted(g ed448VerifyGate) (ok bool) {
	if !validEd448ContextLen(int(g.ctxLen)) || !validEd448PHFlag(g.phFlag) {
		return false
	}
	if !ed448PointAccepted(g.aDecoded, g.aSmallOrder) {
		return false
	}
	if !ed448PointAccepted(g.rDecoded, g.rSmallOrder) {
		return false
	}
	return g.sCanonical
}

/*@
requires acc(s)
requires forall i int :: 0 <= i && i < SeedSize ==> 0 <= s[i] && s[i] <= 255
ensures  acc(s)
ensures  forall i int :: 0 <= i && i < SeedSize ==> 0 <= s[i] && s[i] <= 255
ensures  0 <= s[0] && s[0] <= 252 && int(s[0]) % 4 == 0
ensures  128 <= s[55] && s[55] <= 255
ensures  s[56] == 0
ensures  forall i int :: 1 <= i && i < 55 ==> s[i] == old(s[i])
@*/

func clampEd448ScalarVerified(s *[SeedSize]byte) {
	c0 := kernels.X448ClampLow(uint8(s[0]))
	s[0] = byte(c0)
	c55 := kernels.X448ClampHigh(uint8(s[55]))
	s[55] = byte(c55)
	s[56] = 0
}

/*@
requires acc(limbs, 1/4)
requires forall i int :: 0 <= i && i < ed448Limbs ==> 0 <= limbs[i]
ensures  acc(limbs, 1/4)
ensures  forall i int :: 0 <= i && i < ed448Limbs ==> 0 <= limbs[i]
ensures  ok ==> forall i int :: 0 <= i && i < ed448Limbs ==> 0 <= limbs[i] && limbs[i] < ed448Radix56Base
@*/

func ed448CheckCanonicalLimbs(limbs *[ed448Limbs]uint64) (ok bool) {
	//@ invariant 0 <= i && i <= ed448Limbs && acc(limbs, 1/4)
	//@ invariant forall k int :: 0 <= k && k < ed448Limbs ==> 0 <= limbs[k]
	//@ invariant forall k int :: 0 <= k && k < i ==> limbs[k] < ed448Radix56Base
	for i := 0; i < ed448Limbs; {
		if limbs[i] >= ed448Radix56Base {
			return false
		}
		i++
	}
	c := (limbs[0] + 1) / ed448Radix56Base
	//@ invariant 1 <= i && i <= 4 && acc(limbs, 1/4) && (c == 0 || c == 1)
	//@ invariant forall k int :: 0 <= k && k < ed448Limbs ==> 0 <= limbs[k] && limbs[k] < ed448Radix56Base
	for i := 1; i < 4; {
		c = (limbs[i] + c) / ed448Radix56Base
		i++
	}
	c = (limbs[4] + c + 1) / ed448Radix56Base
	//@ invariant 5 <= i && i <= ed448Limbs && acc(limbs, 1/4) && (c == 0 || c == 1)
	//@ invariant forall k int :: 0 <= k && k < ed448Limbs ==> 0 <= limbs[k] && limbs[k] < ed448Radix56Base
	for i := 5; i < ed448Limbs; {
		c = (limbs[i] + c) / ed448Radix56Base
		i++
	}
	return c == 0
}

/*@
requires true
ensures  ok == (vCount == combV && wBits == combW && eBits == combE && tableSize == combTableSize)
ensures  ok ==> totalEntries == 32 && paddedBits == 448 && paddedBits > 446 && eBits*vCount == combD
ensures  !ok ==> totalEntries == 0 && paddedBits == 0
@*/

func ed448ValidCombGeometry(vCount, wBits, eBits, tableSize int) (totalEntries, paddedBits int, ok bool) {
	if vCount != combV || wBits != combW || eBits != combE || tableSize != combTableSize {
		return 0, 0, false
	}
	return vCount * tableSize, vCount * wBits * eBits, true
}

/*@
pure
decreases
@*/

func validEd448WindowSchedule(st ed448WindowSchedule) bool {
	return 0 <= st.remaining && st.remaining <= combD && st.nextWindow == st.remaining-1
}

/*@
requires true
ensures  validEd448WindowSchedule(st)
ensures  st.nextWindow == combD - 1 && st.remaining == combD
@*/

func initEd448WindowSchedule() (st ed448WindowSchedule) {
	return ed448WindowSchedule{
		nextWindow: combD - 1,
		remaining:  combD,
	}
}

/*@
pure
decreases
@*/

func ed448WindowFinished(st ed448WindowSchedule) bool {
	return validEd448WindowSchedule(st) && st.remaining == 0
}

/*@
requires true
ensures  ok == (validEd448WindowSchedule(st) && st.remaining > 0)
ensures  ok ==> validEd448WindowSchedule(next) && next.remaining == st.remaining - 1
ensures  ok ==> 0 <= w && w < combD && w == int(st.nextWindow)
ensures  !ok ==> next == st && w == 0
@*/

func stepEd448WindowSchedule(st ed448WindowSchedule) (next ed448WindowSchedule, w int, ok bool) {
	if !validEd448WindowSchedule(st) || st.remaining <= 0 {
		return st, 0, false
	}
	w = int(st.nextWindow)
	next = ed448WindowSchedule{
		nextWindow: st.nextWindow - 1,
		remaining:  st.remaining - 1,
	}
	return next, w, true
}

/*@
requires true
ensures  ok == (0 <= w && w < combD)
ensures  ok ==> 0 <= wordIdx && wordIdx < ed448ScalarLimbs && 0 <= bitShift && bitShift <= 60 && bitShift % 4 == 0
ensures  ok ==> wordIdx*16 + bitShift/4 == w
ensures  !ok ==> wordIdx == 0 && bitShift == 0
@*/

func ed448WindowNibblePos(w int) (wordIdx, bitShift int, ok bool) {
	if w < 0 || w >= combD {
		return 0, 0, false
	}
	return w / 16, (w % 16) * 4, true
}

/*@
requires acc(sig, 1/4) && acc(rOut) && acc(sOut)
ensures  acc(sig, 1/4) && acc(rOut) && acc(sOut)
ensures  forall i int :: 0 <= i && i < PublicKeySize ==> rOut[i] == sig[i] && sOut[i] == sig[PublicKeySize+i]
@*/

func ed448SplitSigParts(sig *[SignatureSize]byte, rOut, sOut *[PublicKeySize]byte) {
	//@ invariant 0 <= i && i <= PublicKeySize && acc(sig, 1/4) && acc(rOut) && acc(sOut)
	//@ invariant forall k int :: 0 <= k && k < i ==> rOut[k] == sig[k] && sOut[k] == sig[PublicKeySize+k]
	for i := 0; i < PublicKeySize; {
		rOut[i] = sig[i]
		sOut[i] = sig[PublicKeySize+i]
		i++
	}
}

/*@
requires acc(dst) && acc(first, 1/4) && acc(second, 1/4)
ensures  acc(dst) && acc(first, 1/4) && acc(second, 1/4)
ensures  forall i int :: 0 <= i && i < SeedSize ==> dst[i] == first[i] && dst[SeedSize+i] == second[i]
@*/

func ed448JoinPair57(dst *[SignatureSize]byte, first, second *[SeedSize]byte) {
	//@ invariant 0 <= i && i <= SeedSize && acc(dst) && acc(first, 1/4) && acc(second, 1/4)
	//@ invariant forall k int :: 0 <= k && k < i ==> dst[k] == first[k] && dst[SeedSize+k] == second[k]
	for i := 0; i < SeedSize; {
		dst[i] = first[i]
		dst[SeedSize+i] = second[i]
		i++
	}
}
