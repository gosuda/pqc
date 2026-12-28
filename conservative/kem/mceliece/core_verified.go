package mceliece

// Layer 1 Gobra-subset pure core for ISO/IEC 18033-2 Classic McEliece
// (all 10 parameter sets: 348864/460896/6688128/6960119/8192128 regular and 'f'):
// parameter validation, GF(2^m) parameter bounds, Benes network plan and layer
// stride/control-bit offset bounds, Berlekamp-Massey buffer/iteration bounds,
// syndrome and PK/SK/CT length/layout bounds, support index bounds, and
// semi-systematic column-pivot split bounds. Free of imports, locks, syscalls,
// clear(), range loops, and heap allocations.

const (
	mcelieceCoreID348864   uint8 = 1
	mcelieceCoreID348864f  uint8 = 2
	mcelieceCoreID460896   uint8 = 3
	mcelieceCoreID460896f  uint8 = 4
	mcelieceCoreID6688128  uint8 = 5
	mcelieceCoreID6688128f uint8 = 6
	mcelieceCoreID6960119  uint8 = 7
	mcelieceCoreID6960119f uint8 = 8
	mcelieceCoreID8192128  uint8 = 9
	mcelieceCoreID8192128f uint8 = 10

	mcelieceCoreSeedSize   = 32
	mcelieceCoreSSSize     = 32
	mcelieceCoreSKHdrBytes = 40
	mcelieceCoreMaxM       = 13
	mcelieceCoreMaxQ       = 8192
	mcelieceCoreMaxT       = 128
	mcelieceCoreMaxMT      = 1664
	mcelieceCoreMaxCTBytes = 208
	mcelieceCoreMaxNBytes  = 1024
	mcelieceCoreMaxSKBytes = 14120
	mcelieceCoreMaxPKBytes = 1357824
)

// mcelieceParamLayout holds fixed-width verified sizes for one Classic McEliece set.
type mcelieceParamLayout struct {
	ID         uint8
	SemiSys    bool
	M          uint8
	Q          uint16
	N          uint16
	T          uint16
	MT         uint16
	K          uint16
	NBytes     uint16
	PKRowBytes uint16
	PKBytes    int32
	CTBytes    uint16
	CBitsBytes uint16
	SKBytes    uint16
	RowWords   uint16
	PRGLen     int32
}

// mcelieceSKLayout holds verified contiguous end offsets of the 5 expanded SK parts.
type mcelieceSKLayout struct {
	SeedEnd  int32
	CMaskEnd int32
	GPolyEnd int32
	CBitsEnd int32
	SEnd     int32
}

// mcelieceBenesPlan holds verified dimensions for a (2*m-1)-layer Benes network.
type mcelieceBenesPlan struct {
	M          int32
	Q          int32
	HalfQ      int32
	NumLayers  int32
	TotalBits  int32
	TotalBytes int32
}

// mcelieceBenesLayerStep holds verified per-layer stride and control-bit base offset.
type mcelieceBenesLayerStep struct {
	Stage   int32
	Stride  int32
	BitBase int32
}

// mcelieceSyndromeLayout holds verified syndrome encoding buffer and tail-shift bounds.
type mcelieceSyndromeLayout struct {
	MT         int32
	K          int32
	NBytes     int32
	CTBytes    int32
	PKRowBytes int32
	PKBytes    int32
	ETailStart int32
	ETailShift uint8
}

/*@
pure
decreases
@*/

func validMcElieceParamIDCore(id uint8) bool {
	return id >= mcelieceCoreID348864 && id <= mcelieceCoreID8192128f
}

/*@
requires true
ensures  ok == (id >= mcelieceCoreID348864 && id <= mcelieceCoreID6688128f)
ensures  ok ==> lay.ID == id && ((lay.M == 12 && lay.Q == 4096) || (lay.M == 13 && lay.Q == 8192))
ensures  ok ==> int(lay.MT) == int(lay.M)*int(lay.T) && 0 < lay.T && lay.T <= mcelieceCoreMaxT && 32 < lay.MT && lay.MT <= mcelieceCoreMaxMT
ensures  ok ==> int(lay.MT)+int(lay.K) == int(lay.N) && 0 < lay.K && lay.N <= lay.Q && 0 < lay.NBytes && int(lay.NBytes)*8 == int(lay.N) && lay.NBytes <= mcelieceCoreMaxNBytes
ensures  ok ==> int(lay.PKRowBytes) == (int(lay.K)+7)/8 && 0 < lay.PKRowBytes && lay.PKRowBytes <= lay.NBytes && int(lay.PKBytes) == int(lay.MT)*int(lay.PKRowBytes) && lay.PKBytes <= mcelieceCoreMaxPKBytes
ensures  ok ==> int(lay.CTBytes) == (int(lay.MT)+7)/8 && 0 < lay.CTBytes && lay.CTBytes <= mcelieceCoreMaxCTBytes
ensures  ok ==> int(lay.CBitsBytes) == ((2*int(lay.M)-1)*(int(lay.Q)/2))/8 && 5888 <= lay.CBitsBytes
ensures  ok ==> int(lay.SKBytes) == mcelieceCoreSKHdrBytes+2*int(lay.T)+int(lay.CBitsBytes)+int(lay.NBytes) && lay.SKBytes <= mcelieceCoreMaxSKBytes
ensures  ok ==> int(lay.RowWords)%8 == 0 && int(lay.RowWords)*64 >= int(lay.N) && 0 < lay.RowWords && lay.RowWords <= 128
ensures  ok ==> int(lay.PRGLen) == int(lay.NBytes)+4*int(lay.Q)+2*int(lay.T)+mcelieceCoreSeedSize
ensures  ok ==> int(lay.MT)/8+int(lay.PKRowBytes) == int(lay.NBytes)
ensures  !ok ==> lay.N == 0 && lay.PKBytes == 0 && lay.SKBytes == 0 && lay.CTBytes == 0
@*/

func lookupMcElieceLowLayoutCore(id uint8) (lay mcelieceParamLayout, ok bool) {
	if id == mcelieceCoreID348864 || id == mcelieceCoreID348864f {
		return mcelieceParamLayout{
			ID: id, SemiSys: id == mcelieceCoreID348864f,
			M: 12, Q: 4096, N: 3488, T: 64, MT: 768, K: 2720, NBytes: 436,
			PKRowBytes: 340, PKBytes: 261120, CTBytes: 96, CBitsBytes: 5888,
			SKBytes: 6492, RowWords: 56, PRGLen: 16980,
		}, true
	}
	if id == mcelieceCoreID460896 || id == mcelieceCoreID460896f {
		return mcelieceParamLayout{
			ID: id, SemiSys: id == mcelieceCoreID460896f,
			M: 13, Q: 8192, N: 4608, T: 96, MT: 1248, K: 3360, NBytes: 576,
			PKRowBytes: 420, PKBytes: 524160, CTBytes: 156, CBitsBytes: 12800,
			SKBytes: 13608, RowWords: 72, PRGLen: 33568,
		}, true
	}
	if id == mcelieceCoreID6688128 || id == mcelieceCoreID6688128f {
		return mcelieceParamLayout{
			ID: id, SemiSys: id == mcelieceCoreID6688128f,
			M: 13, Q: 8192, N: 6688, T: 128, MT: 1664, K: 5024, NBytes: 836,
			PKRowBytes: 628, PKBytes: 1044992, CTBytes: 208, CBitsBytes: 12800,
			SKBytes: 13932, RowWords: 112, PRGLen: 33892,
		}, true
	}
	return mcelieceParamLayout{}, false
}

/*@
requires true
ensures  ok == (id >= mcelieceCoreID6960119 && id <= mcelieceCoreID8192128f)
ensures  ok ==> lay.ID == id && lay.M == 13 && lay.Q == 8192
ensures  ok ==> int(lay.MT) == int(lay.M)*int(lay.T) && 0 < lay.T && lay.T <= mcelieceCoreMaxT && 32 < lay.MT && lay.MT <= mcelieceCoreMaxMT
ensures  ok ==> int(lay.MT)+int(lay.K) == int(lay.N) && 0 < lay.K && lay.N <= lay.Q && 0 < lay.NBytes && int(lay.NBytes)*8 == int(lay.N) && lay.NBytes <= mcelieceCoreMaxNBytes
ensures  ok ==> int(lay.PKRowBytes) == (int(lay.K)+7)/8 && 0 < lay.PKRowBytes && lay.PKRowBytes <= lay.NBytes && int(lay.PKBytes) == int(lay.MT)*int(lay.PKRowBytes) && lay.PKBytes <= mcelieceCoreMaxPKBytes
ensures  ok ==> int(lay.CTBytes) == (int(lay.MT)+7)/8 && 0 < lay.CTBytes && lay.CTBytes <= mcelieceCoreMaxCTBytes
ensures  ok ==> int(lay.CBitsBytes) == ((2*int(lay.M)-1)*(int(lay.Q)/2))/8 && 5888 <= lay.CBitsBytes
ensures  ok ==> int(lay.SKBytes) == mcelieceCoreSKHdrBytes+2*int(lay.T)+int(lay.CBitsBytes)+int(lay.NBytes) && lay.SKBytes <= mcelieceCoreMaxSKBytes
ensures  ok ==> int(lay.RowWords)%8 == 0 && int(lay.RowWords)*64 >= int(lay.N) && 0 < lay.RowWords && lay.RowWords <= 128
ensures  ok ==> int(lay.PRGLen) == int(lay.NBytes)+4*int(lay.Q)+2*int(lay.T)+mcelieceCoreSeedSize
ensures  ok ==> int(lay.MT)/8+int(lay.PKRowBytes) == int(lay.NBytes)
ensures  !ok ==> lay.N == 0 && lay.PKBytes == 0 && lay.SKBytes == 0 && lay.CTBytes == 0
@*/

func lookupMcElieceHighLayoutCore(id uint8) (lay mcelieceParamLayout, ok bool) {
	if id == mcelieceCoreID6960119 || id == mcelieceCoreID6960119f {
		return mcelieceParamLayout{
			ID: id, SemiSys: id == mcelieceCoreID6960119f,
			M: 13, Q: 8192, N: 6960, T: 119, MT: 1547, K: 5413, NBytes: 870,
			PKRowBytes: 677, PKBytes: 1047319, CTBytes: 194, CBitsBytes: 12800,
			SKBytes: 13948, RowWords: 112, PRGLen: 33908,
		}, true
	}
	if id == mcelieceCoreID8192128 || id == mcelieceCoreID8192128f {
		return mcelieceParamLayout{
			ID: id, SemiSys: id == mcelieceCoreID8192128f,
			M: 13, Q: 8192, N: 8192, T: 128, MT: 1664, K: 6528, NBytes: 1024,
			PKRowBytes: 816, PKBytes: 1357824, CTBytes: 208, CBitsBytes: 12800,
			SKBytes: 14120, RowWords: 128, PRGLen: 34080,
		}, true
	}
	return mcelieceParamLayout{}, false
}

/*@
requires true
ensures  ok == validMcElieceParamIDCore(id)
ensures  ok ==> lay.ID == id && ((lay.M == 12 && lay.Q == 4096) || (lay.M == 13 && lay.Q == 8192))
ensures  ok ==> int(lay.MT) == int(lay.M)*int(lay.T) && 0 < lay.T && lay.T <= mcelieceCoreMaxT && 32 < lay.MT && lay.MT <= mcelieceCoreMaxMT
ensures  ok ==> int(lay.MT)+int(lay.K) == int(lay.N) && 0 < lay.K && lay.N <= lay.Q && 0 < lay.NBytes && int(lay.NBytes)*8 == int(lay.N) && lay.NBytes <= mcelieceCoreMaxNBytes
ensures  ok ==> int(lay.PKRowBytes) == (int(lay.K)+7)/8 && 0 < lay.PKRowBytes && lay.PKRowBytes <= lay.NBytes && int(lay.PKBytes) == int(lay.MT)*int(lay.PKRowBytes) && lay.PKBytes <= mcelieceCoreMaxPKBytes
ensures  ok ==> int(lay.CTBytes) == (int(lay.MT)+7)/8 && 0 < lay.CTBytes && lay.CTBytes <= mcelieceCoreMaxCTBytes
ensures  ok ==> int(lay.CBitsBytes) == ((2*int(lay.M)-1)*(int(lay.Q)/2))/8 && 5888 <= lay.CBitsBytes
ensures  ok ==> int(lay.SKBytes) == mcelieceCoreSKHdrBytes+2*int(lay.T)+int(lay.CBitsBytes)+int(lay.NBytes) && lay.SKBytes <= mcelieceCoreMaxSKBytes
ensures  ok ==> int(lay.RowWords)%8 == 0 && int(lay.RowWords)*64 >= int(lay.N) && 0 < lay.RowWords && lay.RowWords <= 128
ensures  ok ==> int(lay.PRGLen) == int(lay.NBytes)+4*int(lay.Q)+2*int(lay.T)+mcelieceCoreSeedSize
ensures  ok ==> int(lay.MT)/8+int(lay.PKRowBytes) == int(lay.NBytes)
ensures  !ok ==> lay.N == 0 && lay.PKBytes == 0 && lay.SKBytes == 0 && lay.CTBytes == 0
@*/

func lookupMcElieceParamLayoutCore(id uint8) (lay mcelieceParamLayout, ok bool) {
	if id <= mcelieceCoreID6688128f {
		return lookupMcElieceLowLayoutCore(id)
	}
	return lookupMcElieceHighLayoutCore(id)
}

/*@
requires true
ensures  ok == validMcElieceParamIDCore(id)
ensures  ok ==> (gfMask == 4095 || gfMask == 8191) && 0 < t && t <= mcelieceCoreMaxT
ensures  !ok ==> gfMask == 0 && t == 0
@*/

func validateMcElieceGFParamsCore(id uint8) (gfMask uint16, t int, ok bool) {
	lay, valid := lookupMcElieceParamLayoutCore(id)
	if !valid {
		return uint16(0), 0, false
	}
	return lay.Q - uint16(1), int(lay.T), true
}

/*@
requires true
ensures  ok ==> validMcElieceParamIDCore(id) && 0 < mt && mt <= mcelieceCoreMaxMT && 0 < rowB && rowB <= mcelieceCoreMaxNBytes
ensures  ok ==> 0 <= remBits && remBits < 8 && mt*rowB == pkLen && pkLen <= mcelieceCoreMaxPKBytes
ensures  !ok ==> mt == 0 && rowB == 0 && remBits == 0
@*/

func validateMcEliecePKLenCore(id uint8, pkLen int) (mt int, rowB int, remBits int, ok bool) {
	lay, valid := lookupMcElieceParamLayoutCore(id)
	if !valid || pkLen != int(lay.PKBytes) {
		return 0, 0, 0, false
	}
	return int(lay.MT), int(lay.PKRowBytes), int(lay.K) % 8, true
}

/*@
requires true
ensures  ok ==> validMcElieceParamIDCore(id) && ssLen == mcelieceCoreSSSize && 0 < nBytes && nBytes <= mcelieceCoreMaxNBytes && 0 < ctB && ctB == ctLen && ctB <= mcelieceCoreMaxCTBytes
ensures  !ok ==> nBytes == 0 && ctB == 0
@*/

func validateMcElieceEncapLensCore(id uint8, ssLen int, ctLen int) (nBytes int, ctB int, ok bool) {
	lay, valid := lookupMcElieceParamLayoutCore(id)
	if !valid || ssLen != mcelieceCoreSSSize || ctLen != int(lay.CTBytes) {
		return 0, 0, false
	}
	return int(lay.NBytes), int(lay.CTBytes), true
}

/*@
requires true
ensures  !validMcElieceParamIDCore(id) ==> !ssOK && !ctOK && ctB == 0
ensures  (validMcElieceParamIDCore(id) && ctOK) ==> 0 < ctB && ctB == ctLen && ctB <= mcelieceCoreMaxCTBytes
ensures  (validMcElieceParamIDCore(id) && !ctOK) ==> ctB == 0
@*/

func validateMcElieceDecapLensCore(id uint8, ssLen int, ctLen int) (ssOK bool, ctOK bool, ctB int) {
	lay, valid := lookupMcElieceParamLayoutCore(id)
	if !valid {
		return false, false, 0
	}
	ssOK = ssLen == mcelieceCoreSSSize
	ctOK = ctLen == int(lay.CTBytes)
	if !ctOK {
		return ssOK, false, 0
	}
	return ssOK, true, int(lay.CTBytes)
}

/*@
requires true
ensures  ok ==> validMcElieceParamIDCore(id) && sk.SeedEnd == mcelieceCoreSeedSize && sk.CMaskEnd == mcelieceCoreSKHdrBytes
ensures  ok ==> sk.CMaskEnd < sk.GPolyEnd && sk.GPolyEnd < sk.CBitsEnd && sk.CBitsEnd < sk.SEnd
ensures  ok ==> int(sk.SEnd) == skLen && sk.SEnd <= mcelieceCoreMaxSKBytes
ensures  !ok ==> sk.SeedEnd == 0 && sk.SEnd == 0
@*/

func computeMcElieceSKLayoutCore(id uint8, skLen int) (sk mcelieceSKLayout, ok bool) {
	lay, valid := lookupMcElieceParamLayoutCore(id)
	if !valid || skLen != int(lay.SKBytes) {
		return mcelieceSKLayout{}, false
	}
	gEnd := int32(mcelieceCoreSKHdrBytes) + 2*int32(lay.T)
	cbEnd := gEnd + int32(lay.CBitsBytes)
	return mcelieceSKLayout{
		SeedEnd:  mcelieceCoreSeedSize,
		CMaskEnd: mcelieceCoreSKHdrBytes,
		GPolyEnd: gEnd,
		CBitsEnd: cbEnd,
		SEnd:     cbEnd + int32(lay.NBytes),
	}, true
}

/*@
requires true
ensures  ok == (m == 12 || m == 13)
ensures  (ok && m == 12) ==> bp.M == 12 && bp.Q == 4096 && bp.HalfQ == 2048 && bp.NumLayers == 23 && bp.TotalBits == 47104 && bp.TotalBytes == 5888
ensures  (ok && m == 13) ==> bp.M == 13 && bp.Q == 8192 && bp.HalfQ == 4096 && bp.NumLayers == 25 && bp.TotalBits == 102400 && bp.TotalBytes == 12800
ensures  ok ==> bp.TotalBits == bp.NumLayers*bp.HalfQ && bp.TotalBytes*8 == bp.TotalBits
ensures  !ok ==> bp.M == 0 && bp.Q == 0 && bp.TotalBits == 0
@*/

func computeMcElieceBenesPlanCore(m int) (bp mcelieceBenesPlan, ok bool) {
	if m == 12 {
		return mcelieceBenesPlan{
			M: 12, Q: 4096, HalfQ: 2048, NumLayers: 23, TotalBits: 47104, TotalBytes: 5888,
		}, true
	}
	if m == 13 {
		return mcelieceBenesPlan{
			M: 13, Q: 8192, HalfQ: 4096, NumLayers: 25, TotalBits: 102400, TotalBytes: 12800,
		}, true
	}
	return mcelieceBenesPlan{}, false
}

/*@
requires true
ensures  ok ==> (m == 12 || m == 13) && 0 <= layer && layer < 2*m-1
ensures  ok ==> 0 <= st.Stage && int(st.Stage) < m && 1 <= st.Stride && 2*int(st.Stride) <= arrLen
ensures  ok ==> 0 <= st.BitBase && int(st.BitBase)+int(st.Stride) <= cbitsLen*8
ensures  !ok ==> st.Stage == 0 && st.Stride == 0 && st.BitBase == 0
@*/

func computeMcElieceBenesLayerStepCore(m int, layer int, arrLen int, cbitsLen int) (st mcelieceBenesLayerStep, ok bool) {
	bp, valid := computeMcElieceBenesPlanCore(m)
	if !valid || layer < 0 || layer >= int(bp.NumLayers) || arrLen < int(bp.Q) || cbitsLen < int(bp.TotalBytes) {
		return mcelieceBenesLayerStep{}, false
	}
	d := layer
	if layer >= m {
		d = 2*m - 2 - layer
	}
	stride := 1
	//@ invariant 0 <= k && k <= d && 0 <= d && d < m && (m == 12 || m == 13)
	//@ invariant (m == 12 ==> bp.HalfQ == 2048) && (m == 13 ==> bp.HalfQ == 4096)
	//@ invariant 1 <= stride && stride <= int(bp.HalfQ)
	//@ invariant (k == 0 ==> stride == 1) && (k == 1 ==> stride == 2) && (k == 2 ==> stride == 4) && (k == 3 ==> stride == 8)
	//@ invariant (k == 4 ==> stride == 16) && (k == 5 ==> stride == 32) && (k == 6 ==> stride == 64) && (k == 7 ==> stride == 128)
	//@ invariant (k == 8 ==> stride == 256) && (k == 9 ==> stride == 512) && (k == 10 ==> stride == 1024) && (k == 11 ==> stride == 2048) && (k == 12 ==> stride == 4096)
	for k := 0; k < d; {
		stride = stride * 2
		k++
	}
	bitBase := layer * int(bp.HalfQ)
	return mcelieceBenesLayerStep{
		Stage:   int32(d), //nolint:gosec // d < 13
		Stride:  int32(stride),
		BitBase: int32(bitBase), //nolint:gosec // bitBase <= 98304
	}, true
}

/*@
requires true
ensures  ok ==> validMcElieceParamIDCore(id) && 0 < t && t <= mcelieceCoreMaxT && iters == 2*t && cLen >= t+1 && syndLen >= iters
ensures  !ok ==> t == 0 && iters == 0
@*/

func validateMcElieceBMBoundsCore(id uint8, cLen int, syndLen int) (t int, iters int, ok bool) {
	lay, valid := lookupMcElieceParamLayoutCore(id)
	if !valid {
		return 0, 0, false
	}
	tv := int(lay.T)
	t2 := 2 * tv
	if cLen < tv+1 || syndLen < t2 {
		return 0, 0, false
	}
	return tv, t2, true
}

/*@
requires true
ensures  ok ==> validMcElieceParamIDCore(id) && 0 < n && n <= q && q <= mcelieceCoreMaxQ && supLen >= q && cbitsLen >= 5888
ensures  !ok ==> q == 0 && n == 0
@*/

func validateMcElieceSupportBoundsCore(id uint8, supLen int, cbitsLen int) (q int, n int, ok bool) {
	lay, valid := lookupMcElieceParamLayoutCore(id)
	if !valid || supLen < int(lay.Q) || cbitsLen < int(lay.CBitsBytes) {
		return 0, 0, false
	}
	return int(lay.Q), int(lay.N), true
}

/*@
requires true
ensures  ok ==> validMcElieceParamIDCore(id) && 0 < sl.MT && sl.MT <= mcelieceCoreMaxMT && 0 < sl.NBytes && sl.NBytes <= mcelieceCoreMaxNBytes
ensures  ok ==> 0 < sl.CTBytes && int(sl.CTBytes) <= ctLen && sl.CTBytes <= mcelieceCoreMaxCTBytes
ensures  ok ==> 0 < sl.PKRowBytes && sl.PKRowBytes <= mcelieceCoreMaxNBytes && int(sl.PKBytes) <= pkLen && int(sl.NBytes) <= eLen
ensures  ok ==> sl.ETailStart == sl.MT/8 && int(sl.ETailShift) == int(sl.MT)%8 && sl.ETailStart+sl.PKRowBytes == sl.NBytes
ensures  !ok ==> sl.MT == 0 && sl.CTBytes == 0 && sl.PKRowBytes == 0
@*/

func computeMcElieceSyndromeLayoutCore(id uint8, ctLen int, pkLen int, eLen int) (sl mcelieceSyndromeLayout, ok bool) {
	lay, valid := lookupMcElieceParamLayoutCore(id)
	if !valid || ctLen < int(lay.CTBytes) || pkLen < int(lay.PKBytes) || eLen < int(lay.NBytes) {
		return mcelieceSyndromeLayout{}, false
	}
	mt := int32(lay.MT)
	return mcelieceSyndromeLayout{
		MT:         mt,
		K:          int32(lay.K),
		NBytes:     int32(lay.NBytes),
		CTBytes:    int32(lay.CTBytes),
		PKRowBytes: int32(lay.PKRowBytes),
		PKBytes:    lay.PKBytes,
		ETailStart: mt / 8,
		ETailShift: uint8(mt % 8), //nolint:gosec // mt % 8 in [0, 7]
	}, true
}

/*@
requires true
ensures  ok ==> validMcElieceParamIDCore(id) && 0 < split && split+32 <= mcelieceCoreMaxMT && rowW > 0 && rowW%8 == 0 && (split+32)*rowW <= matLen
ensures  !ok ==> split == 0
@*/

func validateMcElieceSemiSysSplitCore(id uint8, rowW int, matLen int) (split int, ok bool) {
	lay, valid := lookupMcElieceParamLayoutCore(id)
	if !valid || !lay.SemiSys || rowW != int(lay.RowWords) {
		return 0, false
	}
	mt := int(lay.MT)
	if mt*rowW > matLen {
		return 0, false
	}
	return mt - 32, true
}
