package sdith

// Layer 1 Gobra-subset cleanroom SDitH-GF(256) VOLEitH core:
// SDitH L1/L3/L5-GF(256) parameter validation, block/locator/syndrome/witness/VOLE
// signature layout bounds, GF(256) non-zero evaluation point bounds, shuffle
// modulus and Barrett reciprocal invariant predicates, and identity permutation
// initialization. Free of imports, locks, syscalls, clear(), range loops, and
// heap allocations.

const (
	seedHSize  = 16
	seedSKSize = 32

	sdithID1 uint8 = 1
	sdithID3 uint8 = 2
	sdithID5 uint8 = 3

	sdithMaxBlockLen       = 240
	sdithMaxWeightPerBlock = 80
	sdithMaxContextLen     = 255
	sdithBarrettScale      = 16777216

	sdithSigSizeL1 = 7808
	sdithSigSizeL3 = 17712
	sdithSigSizeL5 = 31808
)

type sdithParamSpec struct {
	id       uint8
	n        int32
	k        int32
	blocks   int32
	blockLen int32
	t        int32
	secBytes int32
	numTrees int32
}

type sdithLayout struct {
	m              int32
	blockLen       int32
	hMatBytes      int32
	locBytes       int32
	witnessBytes   int32
	witnessBits    int32
	totalVoleBytes int32
	pkSize         int32
	skSize         int32
	sigSize        int32
}

/*@
pure
decreases
@*/

func validSDitHParamID(id uint8) bool {
	return id >= sdithID1 && id <= sdithID5
}

/*@
pure
decreases
@*/

func isSDitHL1Spec(spec sdithParamSpec) bool {
	return spec.id == sdithID1 && spec.n == 230 && spec.k == 126 && spec.blocks == 2 &&
		spec.blockLen == 115 && spec.t == 40 && spec.secBytes == 16 && spec.numTrees == 16
}

/*@
pure
decreases
@*/

func isSDitHL3Spec(spec sdithParamSpec) bool {
	return spec.id == sdithID3 && spec.n == 352 && spec.k == 192 && spec.blocks == 2 &&
		spec.blockLen == 176 && spec.t == 60 && spec.secBytes == 24 && spec.numTrees == 24
}

/*@
pure
decreases
@*/

func isSDitHL5Spec(spec sdithParamSpec) bool {
	return spec.id == sdithID5 && spec.n == 480 && spec.k == 256 && spec.blocks == 2 &&
		spec.blockLen == 240 && spec.t == 80 && spec.secBytes == 32 && spec.numTrees == 32
}

/*@
pure
decreases
@*/

func validSDitHParamSpec(spec sdithParamSpec) bool {
	return isSDitHL1Spec(spec) || isSDitHL3Spec(spec) || isSDitHL5Spec(spec)
}

/*@
pure
decreases
@*/

func validSDitHContextLen(n int) bool {
	return 0 <= n && n <= sdithMaxContextLen
}

/*@
pure
decreases
@*/

func sdithValidBarrettRecip(mod uint16, recip uint32) bool {
	return 1 <= mod && int(mod) <= sdithMaxBlockLen &&
		uint64(recip)*uint64(mod) >= sdithBarrettScale &&
		uint64(recip)*uint64(mod) < sdithBarrettScale+uint64(mod)
}

/*@
requires true
ensures  ok == validSDitHParamID(id)
ensures  ok ==> validSDitHParamSpec(spec) && spec.id == id
@*/

func sdithParamSpecForID(id uint8) (spec sdithParamSpec, ok bool) {
	if id == sdithID1 {
		return sdithParamSpec{id: sdithID1, n: 230, k: 126, blocks: 2, blockLen: 115, t: 40, secBytes: 16, numTrees: 16}, true
	}
	if id == sdithID3 {
		return sdithParamSpec{id: sdithID3, n: 352, k: 192, blocks: 2, blockLen: 176, t: 60, secBytes: 24, numTrees: 24}, true
	}
	if id == sdithID5 {
		return sdithParamSpec{id: sdithID5, n: 480, k: 256, blocks: 2, blockLen: 240, t: 80, secBytes: 32, numTrees: 32}, true
	}
	return sdithParamSpec{}, false
}

/*@
requires true
ensures  ok == validSDitHParamSpec(spec)
ensures  ok ==> lay.m == spec.n-spec.k && lay.blockLen == spec.blockLen && lay.blockLen*spec.blocks == spec.n && lay.blockLen <= sdithMaxBlockLen
ensures  ok ==> lay.hMatBytes == lay.m*spec.k && lay.locBytes == spec.blocks*spec.t
ensures  ok ==> lay.witnessBytes == spec.n+lay.locBytes && lay.witnessBits == lay.witnessBytes*8
ensures  ok ==> lay.totalVoleBytes == lay.witnessBytes+spec.secBytes
ensures  ok ==> lay.pkSize == seedHSize+lay.m && lay.skSize == seedSKSize
ensures  ok ==> (spec.id == sdithID1 ==> lay.sigSize == sdithSigSizeL1) &&
	(spec.id == sdithID3 ==> lay.sigSize == sdithSigSizeL3) &&
	(spec.id == sdithID5 ==> lay.sigSize == sdithSigSizeL5)
@*/

func sdithComputeLayout(spec sdithParamSpec) (lay sdithLayout, ok bool) {
	if !validSDitHParamSpec(spec) {
		return sdithLayout{}, false
	}
	m := spec.n - spec.k
	hMatBytes := m * spec.k
	locBytes := spec.blocks * spec.t
	witnessBytes := spec.n + locBytes
	witnessBits := witnessBytes * 8
	totalVoleBytes := witnessBytes + spec.secBytes
	pkSize := seedHSize + m
	comBytes := 2 * spec.secBytes
	sumDepths := spec.secBytes * 8
	sigSize := 3*spec.secBytes + witnessBytes + (spec.numTrees-1)*totalVoleBytes + spec.numTrees*comBytes + sumDepths*spec.secBytes
	return sdithLayout{
		m:              m,
		blockLen:       spec.blockLen,
		hMatBytes:      hMatBytes,
		locBytes:       locBytes,
		witnessBytes:   witnessBytes,
		witnessBits:    witnessBits,
		totalVoleBytes: totalVoleBytes,
		pkSize:         pkSize,
		skSize:         seedSKSize,
		sigSize:        sigSize,
	}, true
}

/*@
requires true
ensures  ok == (validSDitHParamSpec(spec) && pkLen == seedHSize+int(spec.n-spec.k) && skLen == seedSKSize &&
	((spec.id == sdithID1 && sigLen == sdithSigSizeL1) ||
		(spec.id == sdithID3 && sigLen == sdithSigSizeL3) ||
		(spec.id == sdithID5 && sigLen == sdithSigSizeL5)))
@*/

func sdithValidateKeySigLens(spec sdithParamSpec, pkLen, skLen, sigLen int) (ok bool) {
	lay, valid := sdithComputeLayout(spec)
	if !valid {
		return false
	}
	return pkLen == int(lay.pkSize) && skLen == int(lay.skSize) && sigLen == int(lay.sigSize)
}

/*@
requires true
ensures  ok == (validSDitHParamSpec(spec) && 0 <= blk && blk < int(spec.blocks))
ensures  ok ==> lo == blk*int(spec.blockLen) && hi == lo+int(spec.blockLen) && 0 <= lo && hi <= int(spec.n)
ensures  !ok ==> lo == 0 && hi == 0
@*/

func sdithBlockSliceBounds(spec sdithParamSpec, blk int) (lo, hi int, ok bool) {
	if !validSDitHParamSpec(spec) || blk < 0 || blk >= int(spec.blocks) {
		return 0, 0, false
	}
	lo = blk * int(spec.blockLen)
	return lo, lo + int(spec.blockLen), true
}

/*@
requires true
ensures  ok == (validSDitHParamSpec(spec) && 0 <= blk && blk < int(spec.blocks))
ensures  ok ==> lo == blk*int(spec.t) && hi == lo+int(spec.t) && 0 <= lo && hi <= int(spec.blocks)*int(spec.t)
ensures  !ok ==> lo == 0 && hi == 0
@*/

func sdithLocatorCoeffBounds(spec sdithParamSpec, blk int) (lo, hi int, ok bool) {
	if !validSDitHParamSpec(spec) || blk < 0 || blk >= int(spec.blocks) {
		return 0, 0, false
	}
	lo = blk * int(spec.t)
	return lo, lo + int(spec.t), true
}

/*@
requires true
ensures  ok == (validSDitHParamSpec(spec) && 0 <= blk && blk < int(spec.blocks) && 0 <= deg && deg < int(spec.t))
ensures  ok ==> idx == int(spec.n)+blk*int(spec.t)+deg && int(spec.n) <= idx && idx < int(spec.n)+int(spec.blocks)*int(spec.t)
ensures  !ok ==> idx == 0
@*/

func sdithWitnessLocatorIndex(spec sdithParamSpec, blk, deg int) (idx int, ok bool) {
	if !validSDitHParamSpec(spec) || blk < 0 || blk >= int(spec.blocks) || deg < 0 || deg >= int(spec.t) {
		return 0, false
	}
	return int(spec.n) + blk*int(spec.t) + deg, true
}

/*@
requires true
ensures  ok == (validSDitHParamSpec(spec) && 0 <= row && row < int(spec.n-spec.k))
ensures  ok ==> lo == row*int(spec.k) && hi == lo+int(spec.k) && 0 <= lo && hi <= int(spec.n-spec.k)*int(spec.k)
ensures  !ok ==> lo == 0 && hi == 0
@*/

func sdithSyndromeRowBounds(spec sdithParamSpec, row int) (lo, hi int, ok bool) {
	if !validSDitHParamSpec(spec) || row < 0 || row >= int(spec.n-spec.k) {
		return 0, 0, false
	}
	lo = row * int(spec.k)
	return lo, lo + int(spec.k), true
}

/*@
requires true
ensures  ok == (1 <= blockLen && blockLen <= sdithMaxBlockLen && 0 <= pos && pos < blockLen)
ensures  ok ==> 1 <= alpha && int(alpha) == pos+1 && int(alpha) <= sdithMaxBlockLen
ensures  !ok ==> alpha == 0
@*/

func sdithEvalPoint(pos, blockLen int) (alpha byte, ok bool) {
	if blockLen < 1 || blockLen > sdithMaxBlockLen || pos < 0 || pos >= blockLen {
		return byte(0), false
	}
	return byte(pos + 1), true //nolint:gosec // pos+1 in [1, 240]
}

/*@
requires true
ensures  ok == (validSDitHParamSpec(spec) && 0 <= step && step < int(spec.t))
ensures  ok ==> 1 <= mod && int(mod) <= sdithMaxBlockLen && step+int(mod) == int(spec.blockLen)
ensures  !ok ==> mod == 0
@*/

func sdithShuffleModulus(spec sdithParamSpec, step int) (mod uint16, ok bool) {
	if !validSDitHParamSpec(spec) || step < 0 || step >= int(spec.t) {
		return uint16(0), false
	}
	return uint16(int(spec.blockLen) - step), true //nolint:gosec // spec.blockLen-step in [1, 240]
}

/*@
requires forall i int :: 0 <= i && i < len(perm) ==> acc(&perm[i])
ensures  forall i int :: 0 <= i && i < len(perm) ==> acc(&perm[i])
ensures  ok == (1 <= bLen && bLen <= sdithMaxBlockLen && len(perm) == bLen)
ensures  ok ==> forall i int :: 0 <= i && i < bLen ==> int(perm[i]) == i && int(perm[i]) < bLen
@*/

func sdithInitPermIdentity(perm []byte, bLen int) (ok bool) {
	if bLen < 1 || bLen > sdithMaxBlockLen || len(perm) != bLen {
		return false
	}
	//@ invariant 0 <= i && i <= bLen && len(perm) == bLen && 1 <= bLen && bLen <= sdithMaxBlockLen
	//@ invariant forall k int :: 0 <= k && k < len(perm) ==> acc(&perm[k])
	//@ invariant forall k int :: 0 <= k && k < i ==> int(perm[k]) == k && int(perm[k]) < bLen
	for i := 0; i < bLen; {
		perm[i] = byte(i)
		i++
	}
	return true
}

/*@
requires true
ensures  !validSDitHParamSpec(spec) ==> !ok
ensures  ok ==> validSDitHParamSpec(spec) && covered == int(spec.n)
ensures  !ok ==> covered == 0
@*/

func sdithVerifyBlockCoverage(spec sdithParamSpec) (covered int, ok bool) {
	if !validSDitHParamSpec(spec) {
		return 0, false
	}
	covered = 0
	//@ invariant 0 <= blk && blk <= int(spec.blocks) && covered == blk*int(spec.blockLen)
	for blk := 0; blk < int(spec.blocks); {
		lo, hi, bOK := sdithBlockSliceBounds(spec, blk)
		if !bOK || lo != covered {
			return 0, false
		}
		covered = hi
		blk++
	}
	if covered != int(spec.n) {
		return 0, false
	}
	return covered, true
}

/*@
requires true
ensures  ok == (validSDitHParamSpec(spec) && witnessLen == int(spec.n)+int(spec.blocks)*int(spec.t))
ensures  ok ==> xHi == int(spec.n) && locLo == int(spec.n) && locHi == witnessLen
ensures  !ok ==> xHi == 0 && locLo == 0 && locHi == 0
@*/

func sdithWitnessSplitBounds(spec sdithParamSpec, witnessLen int) (xHi, locLo, locHi int, ok bool) {
	if !validSDitHParamSpec(spec) || witnessLen != int(spec.n)+int(spec.blocks)*int(spec.t) {
		return 0, 0, 0, false
	}
	return int(spec.n), int(spec.n), witnessLen, true
}

/*@
requires true
ensures  ok == (validSDitHParamSpec(spec) && polyLen == int(spec.t)+1 && spec.t <= sdithMaxWeightPerBlock)
@*/

func sdithCheckMonicLocatorLen(spec sdithParamSpec, polyLen int) (ok bool) {
	if !validSDitHParamSpec(spec) {
		return false
	}
	return polyLen == int(spec.t)+1
}
