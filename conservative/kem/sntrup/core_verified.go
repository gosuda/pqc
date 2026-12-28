package sntrup

// Layer 1 Gobra-subset pure core for Streamlined NTRU Prime (sntrup761,
// sntrup1013, sntrup1277): parameter validation, RQ/R3/rounded/ciphertext/key
// length and codec bounds, weight-w short polynomial split bounds, and
// JumpDivSteps iteration/scratch/NTT length bounds. Free of imports, locks,
// syscalls, clear(), range loops, and heap allocations.

const (
	sntrupCoreParamID761  uint8 = 1
	sntrupCoreParamID1013 uint8 = 2
	sntrupCoreParamID1277 uint8 = 3

	sntrupCoreSeedSize      = 32
	sntrupCoreSSSize        = 32
	sntrupCoreConfirmBytes  = 32
	sntrupCoreMaxP          = 1277
	sntrupCoreMaxP2048      = 1013
	sntrupCoreMaxSmallBytes = 320
	sntrupCoreMaxPKBytes    = 2067
	sntrupCoreMaxCTBytes    = 1847
	sntrupCoreMaxSKBytes    = 3059
	sntrupCoreMaxRadixHalf  = 639
	sntrupCoreR3Words       = 20
	sntrupCoreEncodeLimit   = 16384
	sntrupCoreJumpDivBase   = 160
	sntrupCoreMaxDivSteps   = 2553
	sntrupCoreNTTMaxN       = 4096

	sntrupCoreCodecRQ      uint8 = 0
	sntrupCoreCodecRounded uint8 = 1
	sntrupCoreCodecSmall   uint8 = 2
)

// sntrupParamLayout holds fixed-width verified sizes for one sntrup parameter set.
type sntrupParamLayout struct {
	ID           uint8
	P            uint16
	Q            uint16
	W            uint16
	Q12          uint16
	RoundedMod   uint16
	RQBytes      uint16
	RoundedBytes uint16
	SmallBytes   uint16
	PKBytes      uint16
	CTBytes      uint16
	SKBytes      uint16
	R3Words      uint16
	DivSteps     uint16
}

// sntrupSKOffsets holds verified contiguous end offsets of the 5 expanded SK parts.
type sntrupSKOffsets struct {
	FEnd    int32
	VEnd    int32
	PKEnd   int32
	RhoEnd  int32
	HashEnd int32
}

// sntrupRadixStep holds verified radix codec step dimensions.
type sntrupRadixStep struct {
	Pairs   int32
	NextLen int32
	HasTail bool
}

// sntrupJumpWorkPlan holds verified buffer dimensions for JumpDivSteps inversion.
type sntrupJumpWorkPlan struct {
	N          int32
	DivSteps   int32
	MatLen     int32
	PoolNeed   int32
	ScratchMin int32
	Use2048    bool
}

// sntrupJumpSplit holds verified recursive split dimensions for one JumpDivSteps call.
type sntrupJumpSplit struct {
	J          int32
	K          int32
	M1Len      int32
	M2Len      int32
	ScratchMin int32
	UseBase    bool
}

/*@
pure
decreases
@*/

func validSNTRUPParamIDCore(id uint8) bool {
	return id == sntrupCoreParamID761 || id == sntrupCoreParamID1013 || id == sntrupCoreParamID1277
}

/*@
requires true
ensures  ok == validSNTRUPParamIDCore(id)
ensures  ok ==> lay.ID == id
ensures  ok ==> 1 < lay.P && lay.P <= sntrupCoreMaxP && 0 < lay.W && lay.W < lay.P
ensures  ok ==> int(lay.Q) == 2*int(lay.Q12)+1 && 0 < lay.Q && int(lay.Q) < sntrupCoreEncodeLimit && 0 < lay.RoundedMod && int(lay.RoundedMod) < sntrupCoreEncodeLimit
ensures  ok ==> int(lay.SmallBytes) == (int(lay.P)+3)/4 && 0 < lay.SmallBytes && lay.SmallBytes <= sntrupCoreMaxSmallBytes
ensures  ok ==> lay.PKBytes == lay.RQBytes && 0 < lay.PKBytes && lay.PKBytes <= sntrupCoreMaxPKBytes
ensures  ok ==> int(lay.CTBytes) == int(lay.RoundedBytes)+sntrupCoreConfirmBytes && 0 < lay.RoundedBytes && lay.CTBytes <= sntrupCoreMaxCTBytes
ensures  ok ==> int(lay.SKBytes) == 3*int(lay.SmallBytes)+int(lay.PKBytes)+sntrupCoreConfirmBytes && lay.SKBytes <= sntrupCoreMaxSKBytes
ensures  ok ==> int(lay.R3Words) == (int(lay.P)+64)/64 && 0 < lay.R3Words && lay.R3Words <= sntrupCoreR3Words
ensures  ok ==> int(lay.DivSteps) == 2*int(lay.P)-1 && int(lay.DivSteps) <= sntrupCoreMaxDivSteps
ensures  !ok ==> lay.P == 0 && lay.PKBytes == 0 && lay.CTBytes == 0 && lay.SKBytes == 0
@*/

func lookupSNTRUPParamLayoutCore(id uint8) (lay sntrupParamLayout, ok bool) {
	if id == sntrupCoreParamID761 {
		return sntrupParamLayout{
			ID: id, P: 761, Q: 4591, W: 286, Q12: 2295, RoundedMod: 1531,
			RQBytes: 1158, RoundedBytes: 1007, SmallBytes: 191,
			PKBytes: 1158, CTBytes: 1039, SKBytes: 1763, R3Words: 12, DivSteps: 1521,
		}, true
	}
	if id == sntrupCoreParamID1013 {
		return sntrupParamLayout{
			ID: id, P: 1013, Q: 7177, W: 448, Q12: 3588, RoundedMod: 2393,
			RQBytes: 1623, RoundedBytes: 1423, SmallBytes: 254,
			PKBytes: 1623, CTBytes: 1455, SKBytes: 2417, R3Words: 16, DivSteps: 2025,
		}, true
	}
	if id == sntrupCoreParamID1277 {
		return sntrupParamLayout{
			ID: id, P: 1277, Q: 7879, W: 492, Q12: 3939, RoundedMod: 2627,
			RQBytes: 2067, RoundedBytes: 1815, SmallBytes: 320,
			PKBytes: 2067, CTBytes: 1847, SKBytes: 3059, R3Words: 20, DivSteps: 2553,
		}, true
	}
	return sntrupParamLayout{}, false
}

/*@
requires true
ensures  ok ==> validSNTRUPParamIDCore(id) && 1 < p && p <= sntrupCoreMaxP && 0 < pkB && pkB == pkLen && pkB <= sntrupCoreMaxPKBytes
ensures  !ok ==> p == 0 && pkB == 0
@*/

func validateSNTRUPPKLenCore(id uint8, pkLen int) (p int, pkB int, ok bool) {
	lay, valid := lookupSNTRUPParamLayoutCore(id)
	if !valid || pkLen != int(lay.PKBytes) {
		return 0, 0, false
	}
	return int(lay.P), int(lay.PKBytes), true
}

/*@
requires true
ensures  ok ==> validSNTRUPParamIDCore(id) && ssLen == sntrupCoreSSSize && 1 < p && p <= sntrupCoreMaxP && 0 < ctB && ctB == ctLen && ctB <= sntrupCoreMaxCTBytes
ensures  !ok ==> p == 0 && ctB == 0
@*/

func validateSNTRUPEncapLensCore(id uint8, ssLen int, ctLen int) (p int, ctB int, ok bool) {
	lay, valid := lookupSNTRUPParamLayoutCore(id)
	if !valid || ssLen != sntrupCoreSSSize || ctLen != int(lay.CTBytes) {
		return 0, 0, false
	}
	return int(lay.P), int(lay.CTBytes), true
}

/*@
requires true
ensures  !validSNTRUPParamIDCore(id) ==> !ssOK && !ctOK && ctB == 0
ensures  (validSNTRUPParamIDCore(id) && ctOK) ==> 0 < ctB && ctB == ctLen && ctB <= sntrupCoreMaxCTBytes
ensures  (validSNTRUPParamIDCore(id) && !ctOK) ==> ctB == 0
@*/

func validateSNTRUPDecapLensCore(id uint8, ssLen int, ctLen int) (ssOK bool, ctOK bool, ctB int) {
	lay, valid := lookupSNTRUPParamLayoutCore(id)
	if !valid {
		return false, false, 0
	}
	ssOK = ssLen == sntrupCoreSSSize
	ctOK = ctLen == int(lay.CTBytes)
	if !ctOK {
		return ssOK, false, 0
	}
	return ssOK, true, int(lay.CTBytes)
}

/*@
requires true
ensures  ok ==> validSNTRUPParamIDCore(id) && 0 < off.FEnd && off.FEnd < off.VEnd && off.VEnd < off.PKEnd && off.PKEnd < off.RhoEnd && off.RhoEnd < off.HashEnd
ensures  ok ==> off.VEnd - off.FEnd == off.FEnd && off.RhoEnd - off.PKEnd == off.FEnd && off.HashEnd - off.RhoEnd == sntrupCoreConfirmBytes
ensures  ok ==> int(off.HashEnd) <= bufLen && int(off.HashEnd) <= sntrupCoreMaxSKBytes
ensures  !ok ==> off.FEnd == 0 && off.HashEnd == 0
@*/

func computeSNTRUPSKLayoutCore(id uint8, bufLen int) (off sntrupSKOffsets, ok bool) {
	lay, valid := lookupSNTRUPParamLayoutCore(id)
	if !valid || bufLen < int(lay.SKBytes) {
		return sntrupSKOffsets{}, false
	}
	sm := int32(lay.SmallBytes)
	pk := int32(lay.PKBytes)
	return sntrupSKOffsets{
		FEnd:    sm,
		VEnd:    2 * sm,
		PKEnd:   2*sm + pk,
		RhoEnd:  3*sm + pk,
		HashEnd: 3*sm + pk + sntrupCoreConfirmBytes,
	}, true
}

/*@
requires true
ensures  ok ==> validSNTRUPParamIDCore(id) && 1 < n && n <= sntrupCoreMaxP && 0 < outBytes && outBytes <= bufLen && 0 < mod && int(mod) < sntrupCoreEncodeLimit
ensures  (ok && mode == sntrupCoreCodecRQ) ==> outBytes <= sntrupCoreMaxPKBytes
ensures  (ok && mode == sntrupCoreCodecRounded) ==> outBytes + sntrupCoreConfirmBytes <= sntrupCoreMaxCTBytes
ensures  (ok && mode == sntrupCoreCodecSmall) ==> outBytes <= sntrupCoreMaxSmallBytes && mod == 3
ensures  !ok ==> n == 0 && outBytes == 0 && mod == 0
@*/

func validateSNTRUPCodecBoundsCore(id uint8, bufLen int, mode uint8) (n int, outBytes int, mod uint16, ok bool) {
	lay, valid := lookupSNTRUPParamLayoutCore(id)
	if !valid {
		return 0, 0, uint16(0), false
	}
	if mode == sntrupCoreCodecRQ {
		if bufLen < int(lay.RQBytes) {
			return 0, 0, uint16(0), false
		}
		return int(lay.P), int(lay.RQBytes), lay.Q, true
	}
	if mode == sntrupCoreCodecRounded {
		if bufLen < int(lay.RoundedBytes) {
			return 0, 0, uint16(0), false
		}
		return int(lay.P), int(lay.RoundedBytes), lay.RoundedMod, true
	}
	if mode == sntrupCoreCodecSmall {
		if bufLen < int(lay.SmallBytes) {
			return 0, 0, uint16(0), false
		}
		return int(lay.P), int(lay.SmallBytes), uint16(3), true
	}
	return 0, 0, uint16(0), false
}

/*@
requires true
ensures  ok == (1 <= n && n <= sntrupCoreMaxP && rLen >= n && mLen >= n)
ensures  ok ==> 0 <= st.Pairs && 2*int(st.Pairs) <= n && int(st.NextLen) == (n+1)/2 && st.NextLen <= sntrupCoreMaxRadixHalf
ensures  (ok && n >= 2) ==> int(st.NextLen) < n
ensures  !ok ==> st.Pairs == 0 && st.NextLen == 0 && !st.HasTail
@*/

func validateSNTRUPRadixStepCore(n int, rLen int, mLen int) (st sntrupRadixStep, ok bool) {
	if n < 1 || n > sntrupCoreMaxP || rLen < n || mLen < n {
		return sntrupRadixStep{}, false
	}
	pairs := n / 2
	rem := n % 2
	return sntrupRadixStep{
		Pairs:   int32(pairs),
		NextLen: int32(pairs + rem),
		HasTail: rem == 1,
	}, true
}

/*@
requires true
ensures  ok == validSNTRUPParamIDCore(id)
ensures  ok ==> 0 < w && w < n && n <= sntrupCoreMaxP
ensures  !ok ==> n == 0 && w == 0
@*/

func validateSNTRUPShortPolyBoundsCore(id uint8) (n int, w int, ok bool) {
	lay, valid := lookupSNTRUPParamLayoutCore(id)
	if !valid {
		return 0, 0, false
	}
	return int(lay.P), int(lay.W), true
}

/*@
requires true
ensures  ok == validSNTRUPParamIDCore(id)
ensures  ok ==> 1 < n && n <= sntrupCoreMaxP && 0 < words && words <= sntrupCoreR3Words && iters == 2*n - 1 && iters <= sntrupCoreMaxDivSteps
ensures  !ok ==> n == 0 && words == 0 && iters == 0
@*/

func validateSNTRUPR3RecipPlanCore(id uint8) (n int, words int, iters int, ok bool) {
	lay, valid := lookupSNTRUPParamLayoutCore(id)
	if !valid {
		return 0, 0, 0, false
	}
	return int(lay.P), int(lay.R3Words), int(lay.DivSteps), true
}

/*@
requires true
ensures  ok == validSNTRUPParamIDCore(id)
ensures  ok ==> 1 < plan.N && plan.N <= sntrupCoreMaxP && plan.DivSteps == 2*plan.N - 1 && plan.MatLen == 2*plan.N
ensures  ok ==> plan.PoolNeed == 4*plan.MatLen && plan.ScratchMin == 10*plan.MatLen
ensures  (ok && plan.Use2048) ==> plan.N <= sntrupCoreMaxP2048 && plan.PoolNeed <= 4*(2*sntrupCoreMaxP2048) && plan.ScratchMin <= 10*(2*sntrupCoreMaxP2048)
ensures  (ok && !plan.Use2048) ==> plan.PoolNeed <= 4*(2*sntrupCoreMaxP) && plan.ScratchMin <= 10*(2*sntrupCoreMaxP)
ensures  !ok ==> plan.N == 0 && plan.DivSteps == 0 && plan.MatLen == 0
@*/

func planSNTRUPJumpWorkCore(id uint8) (plan sntrupJumpWorkPlan, ok bool) {
	lay, valid := lookupSNTRUPParamLayoutCore(id)
	if !valid {
		return sntrupJumpWorkPlan{}, false
	}
	n := int32(lay.P)
	t := int32(lay.DivSteps)
	mLen := 2 * n
	return sntrupJumpWorkPlan{
		N:          n,
		DivSteps:   t,
		MatLen:     mLen,
		PoolNeed:   4 * mLen,
		ScratchMin: 10 * mLen,
		Use2048:    n <= sntrupCoreMaxP2048,
	}, true
}

/*@
requires true
ensures  (t < 1 || t > sntrupCoreMaxDivSteps || fLen < t || gLen < t) ==> !ok
ensures  (ok && sp.UseBase) ==> 1 <= t && t <= sntrupCoreJumpDivBase
ensures  (ok && !sp.UseBase) ==> t > sntrupCoreJumpDivBase && 0 < sp.J && int(sp.J) < t && 0 < sp.K && int(sp.K) < t && int(sp.J)+int(sp.K) == t
ensures  (ok && !sp.UseBase) ==> sp.M1Len == sp.J + 1 && sp.M2Len == sp.K + 1 && sp.ScratchMin == 4*sp.M1Len + 4*sp.M2Len + 2*sp.K && int(sp.ScratchMin) <= scratchLen
ensures  !ok ==> sp.J == 0 && sp.K == 0 && !sp.UseBase
@*/

func planSNTRUPJumpStepCore(t int, fLen int, gLen int, scratchLen int) (sp sntrupJumpSplit, ok bool) {
	if t < 1 || t > sntrupCoreMaxDivSteps || fLen < t || gLen < t {
		return sntrupJumpSplit{}, false
	}
	if t <= sntrupCoreJumpDivBase {
		return sntrupJumpSplit{UseBase: true}, true
	}
	j := t / 2
	k := t - j
	m1 := j + 1
	m2 := k + 1
	need := 4*m1 + 4*m2 + 2*k
	if scratchLen < need {
		return sntrupJumpSplit{}, false
	}
	return sntrupJumpSplit{
		J:          int32(j),
		K:          int32(k),
		M1Len:      int32(m1),
		M2Len:      int32(m2),
		ScratchMin: int32(need),
		UseBase:    false,
	}, true
}

/*@
requires true
ensures  ok == (1 <= need && need <= sntrupCoreNTTMaxN)
ensures  ok ==> 4 <= nttN && nttN <= sntrupCoreNTTMaxN && need <= nttN && 2 <= logN && logN <= 12
ensures  !ok ==> nttN == 0 && logN == 0
@*/

func planSNTRUPNTTLenCore(need int) (nttN int, logN uint8, ok bool) {
	if need < 1 || need > sntrupCoreNTTMaxN {
		return 0, uint8(0), false
	}
	nttN = 4
	logN = uint8(2)
	//@ invariant 4 <= nttN && nttN <= sntrupCoreNTTMaxN && 2 <= logN && logN <= 12
	//@ invariant (logN == 2 ==> nttN == 4) && (logN == 3 ==> nttN == 8) && (logN == 4 ==> nttN == 16) && (logN == 5 ==> nttN == 32)
	//@ invariant (logN == 6 ==> nttN == 64) && (logN == 7 ==> nttN == 128) && (logN == 8 ==> nttN == 256) && (logN == 9 ==> nttN == 512)
	//@ invariant (logN == 10 ==> nttN == 1024) && (logN == 11 ==> nttN == 2048) && (logN == 12 ==> nttN == 4096)
	for nttN < need {
		nttN = nttN * 2
		logN++
	}
	return nttN, logN, true
}
