package hqc

// Layer 1 Gobra-subset pure core for HQC v5.1 (HQC-1, HQC-3, HQC-5):
// parameter validation, canonical public-key padding validation, GF(2^8)
// exponent bounds, Reed-Solomon and Reed-Muller length bounds, dense vector
// byte/word layout bounds, weight/support bounds, Karatsuba split bounds,
// and FO transform ciphertext/implicit-rejection layout bounds.
// Free of imports, locks, syscalls, clear(), range loops, and heap allocations.

const (
	hqcCoreParamID1 uint8 = 1
	hqcCoreParamID3 uint8 = 2
	hqcCoreParamID5 uint8 = 3

	hqcCoreSeedSize    = 32
	hqcCoreSaltSize    = 16
	hqcCoreSSSize      = 32
	hqcCoreKThetaSize  = 64
	hqcCoreMaxN        = 57637
	hqcCoreMaxVecBytes = 7205
	hqcCoreMaxVecWords = 901
	hqcCoreMaxVBytes   = 7200
	hqcCoreMaxPKBytes  = 7237
	hqcCoreMaxCTBytes  = 14421
	hqcCoreMaxK        = 32
	hqcCoreMaxN1       = 90
	hqcCoreMaxDelta    = 29
	hqcCoreMaxW        = 150
	hqcCoreKaratsubaLo = 16

	hqcCoreDomG byte = 0x00
	hqcCoreDomJ byte = 0x03
)

// hqcParamLayout holds fixed-width verified dimensions for one HQC v5.1 set.
type hqcParamLayout struct {
	ID         uint8
	N          int32
	N1         uint16
	N2         uint16
	RMMult     uint8
	K          uint8
	Delta      uint8
	W          uint16
	WR         uint16
	WE         uint16
	VecBytes   uint16
	VecWords   uint16
	VBytes     uint16
	VWords     uint16
	PKBytes    uint16
	CTBytes    uint16
	UnusedBits uint8
}

// hqcRSBounds holds verified Reed-Solomon encoder/decoder dimensions.
type hqcRSBounds struct {
	K        int32
	Delta    int32
	TwoDelta int32
	N1       int32
	MsgStart int32
}

// hqcRMBounds holds verified Reed-Muller encoder/decoder word bounds.
type hqcRMBounds struct {
	N1          int32
	Mult        int32
	WordsPerSym int32
	TotalWords  int32
	VecWords    int32
}

// hqcVecLayout holds verified dense vector byte/word serialization bounds.
type hqcVecLayout struct {
	N         int32
	VecBytes  int32
	VecWords  int32
	FullWords int32
	RemBytes  int32
}

// hqcFOLayout holds verified FO transform ciphertext and domain-separation layout.
type hqcFOLayout struct {
	K       int32
	CTBytes int32
	UBytes  int32
	VBytes  int32
	VWords  int32
	SaltOff int32
	SaltEnd int32
	DomG    byte
	DomJ    byte
}

// hqcKaratsubaSplit holds verified Karatsuba GF(2)[x] recursion split bounds.
type hqcKaratsubaSplit struct {
	Half       int32
	High       int32
	ScratchMin int32
	UseBase    bool
}

/*@
pure
decreases
@*/

func validHQCParamIDCore(id uint8) bool {
	return id == hqcCoreParamID1 || id == hqcCoreParamID3 || id == hqcCoreParamID5
}

/*@
requires true
ensures  ok == validHQCParamIDCore(id)
ensures  ok ==> lay.ID == id && 0 < lay.N && lay.N <= hqcCoreMaxN
ensures  ok ==> int(lay.N1) == int(lay.K)+2*int(lay.Delta) && 0 < lay.K && lay.K <= hqcCoreMaxK && 0 < lay.Delta && lay.Delta <= hqcCoreMaxDelta && 0 < lay.N1 && lay.N1 <= hqcCoreMaxN1
ensures  ok ==> int(lay.N2) == 128*int(lay.RMMult) && (lay.RMMult == 3 || lay.RMMult == 5)
ensures  ok ==> int(lay.VecBytes) == (int(lay.N)+7)/8 && int(lay.VecWords) == (int(lay.N)+63)/64 && 0 < lay.VecBytes && lay.VecBytes <= hqcCoreMaxVecBytes && 0 < lay.VecWords && lay.VecWords <= hqcCoreMaxVecWords
ensures  ok ==> int(lay.VecBytes)%8 > 0 && int(lay.VecBytes)/8 < int(lay.VecWords)
ensures  ok ==> int(lay.VBytes) == int(lay.N1)*int(lay.N2)/8 && 0 < lay.VBytes && int(lay.VWords)*8 == int(lay.VBytes) && int(lay.VWords) == int(lay.N1)*2*int(lay.RMMult) && lay.VWords < lay.VecWords && lay.VBytes <= hqcCoreMaxVBytes
ensures  ok ==> int(lay.PKBytes) == hqcCoreSeedSize+int(lay.VecBytes) && lay.PKBytes <= hqcCoreMaxPKBytes
ensures  ok ==> int(lay.CTBytes) == int(lay.VecBytes)+int(lay.VBytes)+hqcCoreSaltSize && lay.CTBytes <= hqcCoreMaxCTBytes
ensures  ok ==> int(lay.UnusedBits) == int(lay.VecBytes)*8-int(lay.N) && (lay.UnusedBits == 3 || lay.UnusedBits == 5)
ensures  ok ==> 0 < lay.W && lay.W <= lay.WR && lay.WR == lay.WE && lay.WE <= hqcCoreMaxW && int(lay.WE) < int(lay.N)
ensures  !ok ==> lay.N == 0 && lay.PKBytes == 0 && lay.CTBytes == 0
@*/

func lookupHQCParamLayoutCore(id uint8) (lay hqcParamLayout, ok bool) {
	if id == hqcCoreParamID1 {
		return hqcParamLayout{
			ID: id, N: 17669, N1: 46, N2: 384, RMMult: 3, K: 16, Delta: 15,
			W: 67, WR: 76, WE: 76, VecBytes: 2209, VecWords: 277,
			VBytes: 2208, VWords: 276, PKBytes: 2241, CTBytes: 4433, UnusedBits: 3,
		}, true
	}
	if id == hqcCoreParamID3 {
		return hqcParamLayout{
			ID: id, N: 35851, N1: 56, N2: 640, RMMult: 5, K: 24, Delta: 16,
			W: 101, WR: 114, WE: 114, VecBytes: 4482, VecWords: 561,
			VBytes: 4480, VWords: 560, PKBytes: 4514, CTBytes: 8978, UnusedBits: 5,
		}, true
	}
	if id == hqcCoreParamID5 {
		return hqcParamLayout{
			ID: id, N: 57637, N1: 90, N2: 640, RMMult: 5, K: 32, Delta: 29,
			W: 132, WR: 150, WE: 150, VecBytes: 7205, VecWords: 901,
			VBytes: 7200, VWords: 900, PKBytes: 7237, CTBytes: 14421, UnusedBits: 3,
		}, true
	}
	return hqcParamLayout{}, false
}

/*@
requires true
ensures  ok ==> validHQCParamIDCore(id) && hqcCoreSeedSize < pkB && pkB == pkLen && pkB <= hqcCoreMaxPKBytes && int(lastByte) < 32
ensures  !ok ==> pkB == 0
@*/

func validateHQCPKCanonicalCore(id uint8, pkLen int, lastByte byte) (pkB int, ok bool) {
	lay, valid := lookupHQCParamLayoutCore(id)
	if !valid || pkLen != int(lay.PKBytes) {
		return 0, false
	}
	limit := 32
	if lay.UnusedBits == 5 {
		limit = 8
	}
	if int(lastByte) >= limit {
		return 0, false
	}
	return int(lay.PKBytes), true
}

/*@
requires true
ensures  ok ==> validHQCParamIDCore(id) && ssLen == hqcCoreSSSize && 0 < k && k <= hqcCoreMaxK && 0 < ctB && ctB == ctLen && ctB <= hqcCoreMaxCTBytes
ensures  !ok ==> k == 0 && ctB == 0
@*/

func validateHQCEncapLensCore(id uint8, ssLen int, ctLen int) (k int, ctB int, ok bool) {
	lay, valid := lookupHQCParamLayoutCore(id)
	if !valid || ssLen != hqcCoreSSSize || ctLen != int(lay.CTBytes) {
		return 0, 0, false
	}
	return int(lay.K), int(lay.CTBytes), true
}

/*@
requires true
ensures  !validHQCParamIDCore(id) ==> !ssOK && !ctOK && ctB == 0
ensures  (validHQCParamIDCore(id) && ctOK) ==> 0 < ctB && ctB == ctLen && ctB <= hqcCoreMaxCTBytes
ensures  (validHQCParamIDCore(id) && !ctOK) ==> ctB == 0
@*/

func validateHQCDecapLensCore(id uint8, ssLen int, ctLen int) (ssOK bool, ctOK bool, ctB int) {
	lay, valid := lookupHQCParamLayoutCore(id)
	if !valid {
		return false, false, 0
	}
	ssOK = ssLen == hqcCoreSSSize
	ctOK = ctLen == int(lay.CTBytes)
	if !ctOK {
		return ssOK, false, 0
	}
	return ssOK, true, int(lay.CTBytes)
}

/*@
requires true
ensures  ok ==> validHQCParamIDCore(id) && 0 < fo.K && fo.K <= hqcCoreMaxK
ensures  ok ==> 0 < fo.UBytes && 0 < fo.VBytes && fo.SaltOff == fo.UBytes+fo.VBytes && fo.SaltEnd == fo.SaltOff+hqcCoreSaltSize
ensures  ok ==> fo.SaltEnd == fo.CTBytes && int(fo.CTBytes) <= ctLen && fo.CTBytes <= hqcCoreMaxCTBytes
ensures  ok ==> fo.VWords*8 == fo.VBytes && fo.VWords < hqcCoreMaxVecWords
ensures  ok ==> fo.DomG == hqcCoreDomG && fo.DomJ == hqcCoreDomJ && fo.DomG != fo.DomJ
ensures  !ok ==> fo.CTBytes == 0 && fo.K == 0
@*/

func validateHQCFOLayoutCore(id uint8, ctLen int) (fo hqcFOLayout, ok bool) {
	lay, valid := lookupHQCParamLayoutCore(id)
	if !valid || ctLen < int(lay.CTBytes) {
		return hqcFOLayout{}, false
	}
	uB := int32(lay.VecBytes)
	vB := int32(lay.VBytes)
	return hqcFOLayout{
		K:       int32(lay.K),
		CTBytes: int32(lay.CTBytes),
		UBytes:  uB,
		VBytes:  vB,
		VWords:  int32(lay.VWords),
		SaltOff: uB + vB,
		SaltEnd: uB + vB + hqcCoreSaltSize,
		DomG:    hqcCoreDomG,
		DomJ:    hqcCoreDomJ,
	}, true
}

/*@
requires acc(kOut) && acc(thetaOut) && acc(kTheta, 1/8)
ensures  acc(kOut) && acc(thetaOut) && acc(kTheta, 1/8)
ensures  forall i int :: 0 <= i && i < hqcCoreSSSize ==> kOut[i] == kTheta[i]
ensures  forall i int :: 0 <= i && i < hqcCoreSeedSize ==> thetaOut[i] == kTheta[hqcCoreSSSize+i]
@*/

func splitHQCKThetaCore(kOut *[hqcCoreSSSize]byte, thetaOut *[hqcCoreSeedSize]byte, kTheta *[hqcCoreKThetaSize]byte) {
	//@ invariant 0 <= i && i <= hqcCoreSSSize && acc(kOut) && acc(thetaOut) && acc(kTheta, 1/8)
	//@ invariant forall m int :: 0 <= m && m < i ==> kOut[m] == kTheta[m]
	for i := 0; i < hqcCoreSSSize; {
		kOut[i] = kTheta[i]
		i++
	}
	//@ invariant 0 <= j && j <= hqcCoreSeedSize && acc(kOut) && acc(thetaOut) && acc(kTheta, 1/8)
	//@ invariant forall m int :: 0 <= m && m < hqcCoreSSSize ==> kOut[m] == kTheta[m]
	//@ invariant forall m int :: 0 <= m && m < j ==> thetaOut[m] == kTheta[hqcCoreSSSize+m]
	for j := 0; j < hqcCoreSeedSize; {
		thetaOut[j] = kTheta[hqcCoreSSSize+j]
		j++
	}
}

/*@
pure
decreases
@*/

func validateHQCGF256ExpCore(exp int) bool {
	return 0 <= exp && exp <= 255
}

/*@
requires true
ensures  ok ==> validHQCParamIDCore(id) && 0 < rs.Delta && rs.Delta <= hqcCoreMaxDelta && rs.TwoDelta == 2*rs.Delta
ensures  ok ==> 0 < rs.K && rs.K <= hqcCoreMaxK && int(rs.K) <= msgLen && rs.N1 == rs.TwoDelta+rs.K && rs.N1 <= hqcCoreMaxN1
ensures  ok ==> rs.MsgStart == rs.TwoDelta && rs.MsgStart+rs.K == rs.N1
ensures  !ok ==> rs.K == 0 && rs.Delta == 0 && rs.N1 == 0
@*/

func validateHQCRSBoundsCore(id uint8, msgLen int) (rs hqcRSBounds, ok bool) {
	lay, valid := lookupHQCParamLayoutCore(id)
	if !valid || msgLen < int(lay.K) {
		return hqcRSBounds{}, false
	}
	d := int32(lay.Delta)
	k := int32(lay.K)
	t2 := 2 * d
	return hqcRSBounds{
		K:        k,
		Delta:    d,
		TwoDelta: t2,
		N1:       int32(lay.N1),
		MsgStart: t2,
	}, true
}

/*@
requires true
ensures  ok == validHQCParamIDCore(id)
ensures  ok ==> 0 < rm.N1 && rm.N1 <= hqcCoreMaxN1 && (rm.Mult == 3 || rm.Mult == 5)
ensures  ok ==> rm.WordsPerSym == 2*rm.Mult && rm.TotalWords == rm.N1*rm.WordsPerSym && rm.TotalWords < rm.VecWords && rm.VecWords <= hqcCoreMaxVecWords
ensures  !ok ==> rm.N1 == 0 && rm.Mult == 0 && rm.TotalWords == 0
@*/

func validateHQCRMBoundsCore(id uint8) (rm hqcRMBounds, ok bool) {
	lay, valid := lookupHQCParamLayoutCore(id)
	if !valid {
		return hqcRMBounds{}, false
	}
	mult := int32(lay.RMMult)
	return hqcRMBounds{
		N1:          int32(lay.N1),
		Mult:        mult,
		WordsPerSym: 2 * mult,
		TotalWords:  int32(lay.VWords),
		VecWords:    int32(lay.VecWords),
	}, true
}

/*@
requires true
ensures  ok ==> validHQCParamIDCore(id) && 0 < vl.N && vl.N <= hqcCoreMaxN
ensures  ok ==> 0 < vl.VecBytes && int(vl.VecBytes) <= bufLen && vl.VecBytes <= hqcCoreMaxVecBytes
ensures  ok ==> 0 < vl.VecWords && vl.VecWords <= hqcCoreMaxVecWords
ensures  ok ==> vl.FullWords*8+vl.RemBytes == vl.VecBytes && 0 < vl.RemBytes && vl.RemBytes < 8 && vl.FullWords < vl.VecWords
ensures  !ok ==> vl.VecBytes == 0 && vl.VecWords == 0
@*/

func validateHQCVecLayoutCore(id uint8, bufLen int) (vl hqcVecLayout, ok bool) {
	lay, valid := lookupHQCParamLayoutCore(id)
	if !valid || bufLen < int(lay.VecBytes) {
		return hqcVecLayout{}, false
	}
	vb := int32(lay.VecBytes)
	return hqcVecLayout{
		N:         lay.N,
		VecBytes:  vb,
		VecWords:  int32(lay.VecWords),
		FullWords: vb / 8,
		RemBytes:  vb % 8,
	}, true
}

/*@
requires true
ensures  ok ==> validHQCParamIDCore(id) && 0 < wt && wt <= hqcCoreMaxW && wt < n && n <= hqcCoreMaxN
ensures  !ok ==> n == 0
@*/

func validateHQCSupportWeightCore(id uint8, wt int) (n int, ok bool) {
	lay, valid := lookupHQCParamLayoutCore(id)
	if !valid {
		return 0, false
	}
	if wt != int(lay.W) && wt != int(lay.WR) && wt != int(lay.WE) {
		return 0, false
	}
	return int(lay.N), true
}

/*@
requires true
ensures  (n < 1 || n > hqcCoreMaxVecWords || bLen < n || dstLen < 2*n) ==> !ok
ensures  (ok && sp.UseBase) ==> 1 <= n && n <= hqcCoreKaratsubaLo
ensures  (ok && !sp.UseBase) ==> n > hqcCoreKaratsubaLo && 0 < sp.Half && int(sp.Half) < n && 0 < sp.High && int(sp.High) < n && int(sp.Half)+int(sp.High) == n
ensures  (ok && !sp.UseBase) ==> sp.ScratchMin == 4*sp.High && int(sp.ScratchMin) <= scratchLen
ensures  !ok ==> sp.Half == 0 && sp.High == 0 && !sp.UseBase
@*/

func planHQCKaratsubaStepCore(n int, bLen int, dstLen int, scratchLen int) (sp hqcKaratsubaSplit, ok bool) {
	if n < 1 || n > hqcCoreMaxVecWords || bLen < n || dstLen < 2*n {
		return hqcKaratsubaSplit{}, false
	}
	if n <= hqcCoreKaratsubaLo {
		return hqcKaratsubaSplit{UseBase: true}, true
	}
	half := n / 2
	high := n - half
	need := 4 * high
	if scratchLen < need {
		return hqcKaratsubaSplit{}, false
	}
	return hqcKaratsubaSplit{
		Half:       int32(half),
		High:       int32(high),
		ScratchMin: int32(need),
		UseBase:    false,
	}, true
}
