package faest

// Layer 1 Gobra-subset cleanroom FAEST AES-OWF VOLEitH core:
// FAEST-128f/128s/192f/256f parameter validation, AES key-schedule step counters
// (division-free rem/rcon progression and S-box count verification), witness/VOLE/
// signature layout bounds, block and round-key slice bounds, and 16-byte state XOR.
// Free of imports, locks, syscalls, clear(), range loops, and heap allocations.

const (
	faestID128f uint8 = 1
	faestID128s uint8 = 2
	faestID192f uint8 = 3
	faestID256f uint8 = 4

	faestBlockSize     = 16
	faestMaxRconIdx    = 10
	faestMaxContextLen = 255

	faestSigSize128f = 6304
	faestSigSize128s = 4984
	faestSigSize192f = 16944
	faestSigSize256f = 28352
)

type faestParamSpec struct {
	id       uint8
	keyBytes int32
	blocks   int32
	rounds   int32
	ksSBoxes int32
	secBytes int32
	numTrees int32
}

type faestCircuitLayout struct {
	nk             int32
	totalWords     int32
	rkBytes        int32
	encSBoxes      int32
	witnessBytes   int32
	witnessBits    int32
	totalVoleBytes int32
	pkSize         int32
	skSize         int32
	sigSize        int32
}

type faestKSCursor struct {
	nk      int32
	rem     int32
	rconIdx int32
}

type faestKSAction struct {
	subRot     bool
	subOnly    bool
	useRconIdx int32
}

/*@
pure
decreases
@*/

func validFAESTParamID(id uint8) bool {
	return id >= faestID128f && id <= faestID256f
}

/*@
pure
decreases
@*/

func isFAEST128fSpec(spec faestParamSpec) bool {
	return spec.id == faestID128f && spec.keyBytes == 16 && spec.blocks == 1 &&
		spec.rounds == 10 && spec.ksSBoxes == 40 && spec.secBytes == 16 && spec.numTrees == 16
}

/*@
pure
decreases
@*/

func isFAEST128sSpec(spec faestParamSpec) bool {
	return spec.id == faestID128s && spec.keyBytes == 16 && spec.blocks == 1 &&
		spec.rounds == 10 && spec.ksSBoxes == 40 && spec.secBytes == 16 && spec.numTrees == 11
}

/*@
pure
decreases
@*/

func isFAEST192fSpec(spec faestParamSpec) bool {
	return spec.id == faestID192f && spec.keyBytes == 24 && spec.blocks == 2 &&
		spec.rounds == 12 && spec.ksSBoxes == 32 && spec.secBytes == 24 && spec.numTrees == 24
}

/*@
pure
decreases
@*/

func isFAEST256fSpec(spec faestParamSpec) bool {
	return spec.id == faestID256f && spec.keyBytes == 32 && spec.blocks == 2 &&
		spec.rounds == 14 && spec.ksSBoxes == 52 && spec.secBytes == 32 && spec.numTrees == 32
}

/*@
pure
decreases
@*/

func validFAESTParamSpec(spec faestParamSpec) bool {
	return isFAEST128fSpec(spec) || isFAEST128sSpec(spec) || isFAEST192fSpec(spec) || isFAEST256fSpec(spec)
}

/*@
pure
decreases
@*/

func validFAESTNk(nk int32) bool {
	return nk == 4 || nk == 6 || nk == 8
}

/*@
pure
decreases
@*/

func validFAESTKSCursor(cur faestKSCursor) bool {
	return validFAESTNk(cur.nk) &&
		0 <= cur.rem && cur.rem < cur.nk &&
		1 <= cur.rconIdx && cur.rconIdx <= faestMaxRconIdx+1 &&
		(cur.rem != 0 || cur.rconIdx <= faestMaxRconIdx)
}

/*@
pure
decreases
@*/

func validFAESTContextLen(n int) bool {
	return 0 <= n && n <= faestMaxContextLen
}

/*@
requires true
ensures  ok == validFAESTParamID(id)
ensures  ok ==> validFAESTParamSpec(spec) && spec.id == id
@*/

func faestParamSpecForID(id uint8) (spec faestParamSpec, ok bool) {
	if id == faestID128f {
		return faestParamSpec{id: faestID128f, keyBytes: 16, blocks: 1, rounds: 10, ksSBoxes: 40, secBytes: 16, numTrees: 16}, true
	}
	if id == faestID128s {
		return faestParamSpec{id: faestID128s, keyBytes: 16, blocks: 1, rounds: 10, ksSBoxes: 40, secBytes: 16, numTrees: 11}, true
	}
	if id == faestID192f {
		return faestParamSpec{id: faestID192f, keyBytes: 24, blocks: 2, rounds: 12, ksSBoxes: 32, secBytes: 24, numTrees: 24}, true
	}
	if id == faestID256f {
		return faestParamSpec{id: faestID256f, keyBytes: 32, blocks: 2, rounds: 14, ksSBoxes: 52, secBytes: 32, numTrees: 32}, true
	}
	return faestParamSpec{}, false
}

/*@
requires true
ensures  ok == validFAESTParamSpec(spec)
ensures  ok ==> lay.nk == spec.keyBytes/4 && (lay.nk == 4 || lay.nk == 6 || lay.nk == 8)
ensures  ok ==> lay.totalWords == 4*(spec.rounds+1) && lay.rkBytes == 4*lay.totalWords
ensures  ok ==> lay.encSBoxes == spec.blocks*spec.rounds*faestBlockSize
ensures  ok ==> lay.witnessBytes == spec.keyBytes+spec.ksSBoxes+lay.encSBoxes && lay.witnessBits == lay.witnessBytes*8
ensures  ok ==> lay.totalVoleBytes == lay.witnessBytes+spec.secBytes
ensures  ok ==> lay.pkSize == 2*spec.blocks*faestBlockSize && lay.skSize == spec.keyBytes+spec.blocks*faestBlockSize
ensures  ok ==> (spec.id == faestID128f ==> lay.sigSize == faestSigSize128f) && (spec.id == faestID128s ==> lay.sigSize == faestSigSize128s)
ensures  ok ==> (spec.id == faestID192f ==> lay.sigSize == faestSigSize192f) && (spec.id == faestID256f ==> lay.sigSize == faestSigSize256f)
@*/

func faestComputeLayout(spec faestParamSpec) (lay faestCircuitLayout, ok bool) {
	if !validFAESTParamSpec(spec) {
		return faestCircuitLayout{}, false
	}
	nk := spec.keyBytes / 4
	totalWords := 4 * (spec.rounds + 1)
	rkBytes := 4 * totalWords
	encSBoxes := spec.blocks * spec.rounds * faestBlockSize
	witnessBytes := spec.keyBytes + spec.ksSBoxes + encSBoxes
	witnessBits := witnessBytes * 8
	totalVoleBytes := witnessBytes + spec.secBytes
	pkSize := 2 * spec.blocks * faestBlockSize
	skSize := spec.keyBytes + spec.blocks*faestBlockSize
	comBytes := 2 * spec.secBytes
	sumDepths := spec.secBytes * 8
	sigSize := 3*spec.secBytes + witnessBytes + (spec.numTrees-1)*totalVoleBytes + spec.numTrees*comBytes + sumDepths*spec.secBytes
	return faestCircuitLayout{
		nk:             nk,
		totalWords:     totalWords,
		rkBytes:        rkBytes,
		encSBoxes:      encSBoxes,
		witnessBytes:   witnessBytes,
		witnessBits:    witnessBits,
		totalVoleBytes: totalVoleBytes,
		pkSize:         pkSize,
		skSize:         skSize,
		sigSize:        sigSize,
	}, true
}

/*@
requires true
ensures  ok == (validFAESTParamSpec(spec) && pkLen == int(2*spec.blocks*faestBlockSize) && skLen == int(spec.keyBytes+spec.blocks*faestBlockSize))
@*/

func faestValidateKeyLengths(spec faestParamSpec, pkLen, skLen int) (ok bool) {
	lay, valid := faestComputeLayout(spec)
	if !valid {
		return false
	}
	return pkLen == int(lay.pkSize) && skLen == int(lay.skSize)
}

/*@
requires true
ensures  ok == (validFAESTParamSpec(spec) &&
	((spec.id == faestID128f && sigLen == faestSigSize128f) ||
		(spec.id == faestID128s && sigLen == faestSigSize128s) ||
		(spec.id == faestID192f && sigLen == faestSigSize192f) ||
		(spec.id == faestID256f && sigLen == faestSigSize256f)))
@*/

func faestValidateSigLen(spec faestParamSpec, sigLen int) (ok bool) {
	lay, valid := faestComputeLayout(spec)
	if !valid {
		return false
	}
	return sigLen == int(lay.sigSize)
}

/*@
requires true
ensures  !validFAESTKSCursor(cur) ==> !ok
ensures  ok ==> validFAESTKSCursor(cur) && next.nk == cur.nk && 0 <= next.rem && next.rem < cur.nk && 1 <= next.rconIdx && next.rconIdx <= faestMaxRconIdx+1
ensures  ok && act.subRot ==> cur.rem == 0 && !act.subOnly && 1 <= act.useRconIdx && act.useRconIdx <= faestMaxRconIdx && act.useRconIdx == cur.rconIdx && next.rconIdx == cur.rconIdx+1
ensures  ok && act.subOnly ==> cur.nk == 8 && cur.rem == 4 && !act.subRot && act.useRconIdx == 0 && next.rconIdx == cur.rconIdx
ensures  ok && !act.subRot && !act.subOnly ==> act.useRconIdx == 0 && next.rconIdx == cur.rconIdx
@*/

func faestStepKeySchedule(cur faestKSCursor) (next faestKSCursor, act faestKSAction, ok bool) {
	if !validFAESTKSCursor(cur) {
		return faestKSCursor{}, faestKSAction{}, false
	}
	nextRcon := cur.rconIdx
	if cur.rem == 0 {
		act = faestKSAction{subRot: true, useRconIdx: cur.rconIdx}
		nextRcon = cur.rconIdx + 1
	} else if cur.nk == 8 && cur.rem == 4 {
		act = faestKSAction{subOnly: true}
	}
	nextRem := cur.rem + 1
	if nextRem == cur.nk {
		nextRem = 0
	}
	return faestKSCursor{nk: cur.nk, rem: nextRem, rconIdx: nextRcon}, act, true
}

/*@
requires true
ensures  !validFAESTParamSpec(spec) ==> !ok
ensures  ok ==> validFAESTParamSpec(spec) && count == int(spec.ksSBoxes)
ensures  !ok ==> count == 0
@*/

func faestCountKeyScheduleSBoxes(spec faestParamSpec) (count int, ok bool) {
	lay, valid := faestComputeLayout(spec)
	if !valid {
		return 0, false
	}
	cur := faestKSCursor{nk: lay.nk, rem: 0, rconIdx: 1}
	count = 0
	//@ invariant int(lay.nk) <= i && i <= int(lay.totalWords)
	//@ invariant cur.nk == lay.nk && 0 <= cur.rem && cur.rem < lay.nk && 1 <= cur.rconIdx && cur.rconIdx <= faestMaxRconIdx+1
	//@ invariant 0 <= count && count <= 4*(i-int(lay.nk))
	for i := int(lay.nk); i < int(lay.totalWords); {
		nextCur, act, stepOK := faestStepKeySchedule(cur)
		if !stepOK {
			return 0, false
		}
		if act.subRot || act.subOnly {
			count += 4
		}
		cur = nextCur
		i++
	}
	if count != int(spec.ksSBoxes) {
		return 0, false
	}
	return count, true
}

/*@
requires true
ensures  ok == (validFAESTParamSpec(spec) && 0 <= blk && blk < int(spec.blocks))
ensures  ok ==> lo == blk*faestBlockSize && hi == lo+faestBlockSize && 0 <= lo && hi <= int(spec.blocks)*faestBlockSize
ensures  !ok ==> lo == 0 && hi == 0
@*/

func faestBlockSliceBounds(spec faestParamSpec, blk int) (lo, hi int, ok bool) {
	if !validFAESTParamSpec(spec) || blk < 0 || blk >= int(spec.blocks) {
		return 0, 0, false
	}
	lo = blk * faestBlockSize
	return lo, lo + faestBlockSize, true
}

/*@
requires true
ensures  ok == (validFAESTParamSpec(spec) && 0 <= round && round <= int(spec.rounds))
ensures  ok ==> lo == round*faestBlockSize && hi == lo+faestBlockSize && 0 <= lo && hi <= (int(spec.rounds)+1)*faestBlockSize
ensures  !ok ==> lo == 0 && hi == 0
@*/

func faestRoundKeySliceBounds(spec faestParamSpec, round int) (lo, hi int, ok bool) {
	if !validFAESTParamSpec(spec) || round < 0 || round > int(spec.rounds) {
		return 0, 0, false
	}
	lo = round * faestBlockSize
	return lo, lo + faestBlockSize, true
}

/*@
requires true
ensures  ok == (validFAESTParamSpec(spec) && 0 <= idx && idx < int(spec.keyBytes+spec.ksSBoxes+spec.blocks*spec.rounds*faestBlockSize))
@*/

func faestWitnessByteOffset(spec faestParamSpec, idx int) (ok bool) {
	lay, valid := faestComputeLayout(spec)
	if !valid {
		return false
	}
	return idx >= 0 && idx < int(lay.witnessBytes)
}

/*@
requires acc(st)
requires forall i int :: 0 <= i && i < len(rk) ==> acc(&rk[i], 1/4)
ensures  acc(st)
ensures  forall i int :: 0 <= i && i < len(rk) ==> acc(&rk[i], 1/4)
ensures  ok == (len(rk) >= faestBlockSize)
@*/

func faestXORBlock16(st *[faestBlockSize]byte, rk []byte) (ok bool) {
	if len(rk) < faestBlockSize {
		return false
	}
	//@ invariant 0 <= i && i <= faestBlockSize && acc(st) && len(rk) >= faestBlockSize
	//@ invariant forall k int :: 0 <= k && k < len(rk) ==> acc(&rk[k], 1/4)
	for i := 0; i < faestBlockSize; {
		st[i] = st[i] ^ rk[i] //nolint:gosec // i < faestBlockSize <= len(rk)
		i++
	}
	return true
}
