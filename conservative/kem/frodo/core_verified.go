package frodo

// Layer 1 Gobra-subset pure core for ISO/IEC 18033-2 FrodoKEM
// (640/976/1344 x AES/SHAKE = 6 sets): parameter validation, matrix dimension
// and 4-row tile bounds, pack/unpack and mu encode/decode byte-length and
// offset bounds, and FO transform buffer/key/ciphertext layout bounds.
// Free of imports, locks, syscalls, clear(), range loops, and heap allocations.

const (
	frodoCoreID640AES    uint8 = 1
	frodoCoreID640SHAKE  uint8 = 2
	frodoCoreID976AES    uint8 = 3
	frodoCoreID976SHAKE  uint8 = 4
	frodoCoreID1344AES   uint8 = 5
	frodoCoreID1344SHAKE uint8 = 6

	frodoCoreNBar            = 8
	frodoCoreNBarSq          = 64
	frodoCoreLenSeedA        = 16
	frodoCoreMaxN            = 1344
	frodoCoreMaxPKBytes      = 21520
	frodoCoreMaxCTBytes      = 21696
	frodoCoreMaxSKBytes      = 43088
	frodoCoreMaxSeedBytes    = 112
	frodoCoreMaxMu           = 32
	frodoCoreMaxSalt         = 64
	frodoCoreMaxSeedSE       = 64
	frodoCoreMaxSS           = 32
	frodoCoreMaxPKH          = 32
	frodoCoreMaxEntries      = 10752 // nBar * maxN
	frodoCoreMaxEncNoiseB    = 43136 // 2 * (2*nBar*maxN + nBar*nBar)
	frodoCoreMaxKeyGenNoiseB = 43008 // 2 * 2 * nBar * maxN
)

// frodoParamLayout holds fixed-width verified sizes for one ISO FrodoKEM set.
type frodoParamLayout struct {
	ID          uint8
	UseAES      bool
	UseSHAKE256 bool
	N           uint16
	DBits       uint8
	ExtBits     uint8
	CDFLen      uint8
	LenS        uint8
	LenSeedSE   uint8
	LenZ        uint8
	LenMu       uint8
	LenSalt     uint8
	LenPKH      uint8
	LenSS       uint8
	C1Bytes     uint16
	C2Bytes     uint16
	PKBytes     uint16
	CTBytes     uint16
	SKBytes     uint16
	SeedBytes   uint16
}

// frodoCTLayout holds verified contiguous end offsets of (c1 || c2 || salt).
type frodoCTLayout struct {
	C1End   int32
	C2End   int32
	SaltEnd int32
}

// frodoSKLayout holds verified contiguous end offsets of (s || pk || S^T || pkh).
type frodoSKLayout struct {
	SEnd    int32
	PKEnd   int32
	STEnd   int32
	PKHEnd  int32
	STBytes int32
}

// frodoFOPlan holds verified FO transform buffer and noise byte lengths.
type frodoFOPlan struct {
	N            int32
	LenMu        int32
	LenSalt      int32
	LenSeedSE    int32
	LenSS        int32
	LenPKH       int32
	SEKBytes     int32
	CTBytes      int32
	EncNoiseB    int32
	KeyGenNoiseB int32
}

/*@
pure
decreases
@*/

func validFrodoParamIDCore(id uint8) bool {
	return id >= frodoCoreID640AES && id <= frodoCoreID1344SHAKE
}

/*@
requires true
ensures  ok == validFrodoParamIDCore(id)
ensures  ok ==> lay.ID == id && 0 < lay.N && lay.N <= frodoCoreMaxN && int(lay.N)%8 == 0
ensures  ok ==> (lay.DBits == 15 || lay.DBits == 16) && (lay.ExtBits == 2 || lay.ExtBits == 3 || lay.ExtBits == 4)
ensures  ok ==> (lay.CDFLen == 13 || lay.CDFLen == 11 || lay.CDFLen == 7)
ensures  ok ==> int(lay.C1Bytes) == (frodoCoreNBar*int(lay.N)*int(lay.DBits))/8 && int(lay.C2Bytes) == (frodoCoreNBarSq*int(lay.DBits))/8 && 0 < lay.C1Bytes && 0 < lay.C2Bytes
ensures  ok ==> int(lay.PKBytes) == frodoCoreLenSeedA+int(lay.C1Bytes) && lay.PKBytes <= frodoCoreMaxPKBytes
ensures  ok ==> int(lay.CTBytes) == int(lay.C1Bytes)+int(lay.C2Bytes)+int(lay.LenSalt) && lay.CTBytes <= frodoCoreMaxCTBytes
ensures  ok ==> int(lay.SKBytes) == int(lay.LenS)+int(lay.PKBytes)+2*frodoCoreNBar*int(lay.N)+int(lay.LenPKH) && lay.SKBytes <= frodoCoreMaxSKBytes
ensures  ok ==> int(lay.SeedBytes) == int(lay.LenS)+int(lay.LenSeedSE)+int(lay.LenZ) && lay.SeedBytes <= frodoCoreMaxSeedBytes
ensures  ok ==> 0 < lay.LenMu && lay.LenMu <= frodoCoreMaxMu && int(lay.LenMu)*8 == frodoCoreNBarSq*int(lay.ExtBits) && lay.LenSS == lay.LenMu && lay.LenPKH == lay.LenMu && lay.LenS == lay.LenMu
ensures  ok ==> int(lay.LenSeedSE) == 2*int(lay.LenMu) && lay.LenSalt == lay.LenSeedSE && lay.LenZ == frodoCoreLenSeedA
ensures  !ok ==> lay.N == 0 && lay.PKBytes == 0 && lay.CTBytes == 0 && lay.SKBytes == 0
@*/

func lookupFrodoParamLayoutCore(id uint8) (lay frodoParamLayout, ok bool) {
	if id == frodoCoreID640AES || id == frodoCoreID640SHAKE {
		return frodoParamLayout{
			ID: id, UseAES: id == frodoCoreID640AES, UseSHAKE256: false,
			N: 640, DBits: 15, ExtBits: 2, CDFLen: 13,
			LenS: 16, LenSeedSE: 32, LenZ: 16, LenMu: 16, LenSalt: 32, LenPKH: 16, LenSS: 16,
			C1Bytes: 9600, C2Bytes: 120, PKBytes: 9616, CTBytes: 9752, SKBytes: 19888, SeedBytes: 64,
		}, true
	}
	if id == frodoCoreID976AES || id == frodoCoreID976SHAKE {
		return frodoParamLayout{
			ID: id, UseAES: id == frodoCoreID976AES, UseSHAKE256: true,
			N: 976, DBits: 16, ExtBits: 3, CDFLen: 11,
			LenS: 24, LenSeedSE: 48, LenZ: 16, LenMu: 24, LenSalt: 48, LenPKH: 24, LenSS: 24,
			C1Bytes: 15616, C2Bytes: 128, PKBytes: 15632, CTBytes: 15792, SKBytes: 31296, SeedBytes: 88,
		}, true
	}
	if id == frodoCoreID1344AES || id == frodoCoreID1344SHAKE {
		return frodoParamLayout{
			ID: id, UseAES: id == frodoCoreID1344AES, UseSHAKE256: true,
			N: 1344, DBits: 16, ExtBits: 4, CDFLen: 7,
			LenS: 32, LenSeedSE: 64, LenZ: 16, LenMu: 32, LenSalt: 64, LenPKH: 32, LenSS: 32,
			C1Bytes: 21504, C2Bytes: 128, PKBytes: 21520, CTBytes: 21696, SKBytes: 43088, SeedBytes: 112,
		}, true
	}
	return frodoParamLayout{}, false
}

/*@
requires true
ensures  ok ==> validFrodoParamIDCore(id) && 0 < n && n <= frodoCoreMaxN && frodoCoreLenSeedA < pkB && pkB == pkLen && pkB <= frodoCoreMaxPKBytes && 0 < lenPKH && lenPKH <= frodoCoreMaxPKH
ensures  !ok ==> n == 0 && pkB == 0 && lenPKH == 0
@*/

func validateFrodoPKLenCore(id uint8, pkLen int) (n int, pkB int, lenPKH int, ok bool) {
	lay, valid := lookupFrodoParamLayoutCore(id)
	if !valid || pkLen != int(lay.PKBytes) {
		return 0, 0, 0, false
	}
	return int(lay.N), int(lay.PKBytes), int(lay.LenPKH), true
}

/*@
requires true
ensures  ok ==> validFrodoParamIDCore(id) && 0 < sEnd && sEnd < seEnd && seEnd < zEnd && zEnd == seedLen && zEnd <= frodoCoreMaxSeedBytes
ensures  ok ==> zEnd - seEnd == frodoCoreLenSeedA
ensures  !ok ==> sEnd == 0 && seEnd == 0 && zEnd == 0
@*/

func validateFrodoSeedSplitCore(id uint8, seedLen int) (sEnd int, seEnd int, zEnd int, ok bool) {
	lay, valid := lookupFrodoParamLayoutCore(id)
	if !valid || seedLen != int(lay.SeedBytes) {
		return 0, 0, 0, false
	}
	sLen := int(lay.LenS)
	seLen := int(lay.LenSeedSE)
	return sLen, sLen + seLen, int(lay.SeedBytes), true
}

/*@
requires true
ensures  ok ==> validFrodoParamIDCore(id) && 0 < lenMu && lenMu <= frodoCoreMaxMu && 0 < lenSalt && lenSalt <= frodoCoreMaxSalt && ssLen == lenMu
ensures  !ok ==> lenMu == 0 && lenSalt == 0
@*/

func validateFrodoEncapLensCore(id uint8, ssLen int, ctLen int) (lenMu int, lenSalt int, ok bool) {
	lay, valid := lookupFrodoParamLayoutCore(id)
	if !valid || ssLen != int(lay.LenSS) || ctLen != int(lay.CTBytes) {
		return 0, 0, false
	}
	return int(lay.LenMu), int(lay.LenSalt), true
}

/*@
requires true
ensures  !validFrodoParamIDCore(id) ==> !ssOK && !ctOK && ctB == 0 && lenSS == 0
ensures  (validFrodoParamIDCore(id) && ctOK && ssOK) ==> 0 < ctB && ctB == ctLen && ctB <= frodoCoreMaxCTBytes && 0 < lenSS && lenSS == ssLen && lenSS <= frodoCoreMaxSS
ensures  (!ctOK || !ssOK) ==> ctB == 0 && lenSS == 0
@*/

func validateFrodoDecapLensCore(id uint8, ssLen int, ctLen int) (ssOK bool, ctOK bool, ctB int, lenSS int) {
	lay, valid := lookupFrodoParamLayoutCore(id)
	if !valid {
		return false, false, 0, 0
	}
	ssOK = ssLen == int(lay.LenSS)
	ctOK = ctLen == int(lay.CTBytes)
	if !ssOK || !ctOK {
		return ssOK, ctOK, 0, 0
	}
	return true, true, int(lay.CTBytes), int(lay.LenSS)
}

/*@
requires true
ensures  ok ==> validFrodoParamIDCore(id) && 0 < ct.C1End && ct.C1End < ct.C2End && ct.C2End < ct.SaltEnd && int(ct.SaltEnd) <= ctLen && ct.SaltEnd <= frodoCoreMaxCTBytes
ensures  !ok ==> ct.C1End == 0 && ct.C2End == 0 && ct.SaltEnd == 0
@*/

func computeFrodoCTLayoutCore(id uint8, ctLen int) (ct frodoCTLayout, ok bool) {
	lay, valid := lookupFrodoParamLayoutCore(id)
	if !valid || ctLen < int(lay.CTBytes) {
		return frodoCTLayout{}, false
	}
	c1 := int32(lay.C1Bytes)
	c2 := int32(lay.C2Bytes)
	return frodoCTLayout{
		C1End:   c1,
		C2End:   c1 + c2,
		SaltEnd: int32(lay.CTBytes),
	}, true
}

/*@
requires true
ensures  ok ==> validFrodoParamIDCore(id) && 0 < sk.SEnd && sk.SEnd < sk.PKEnd && sk.PKEnd < sk.STEnd && sk.STEnd < sk.PKHEnd
ensures  ok ==> sk.STEnd - sk.PKEnd == sk.STBytes && int(sk.PKHEnd) <= skLen && sk.PKHEnd <= frodoCoreMaxSKBytes
ensures  !ok ==> sk.SEnd == 0 && sk.PKHEnd == 0
@*/

func computeFrodoSKLayoutCore(id uint8, skLen int) (sk frodoSKLayout, ok bool) {
	lay, valid := lookupFrodoParamLayoutCore(id)
	if !valid || skLen < int(lay.SKBytes) {
		return frodoSKLayout{}, false
	}
	sEnd := int32(lay.LenS)
	pkEnd := sEnd + int32(lay.PKBytes)
	stBytes := 2 * frodoCoreNBar * int32(lay.N)
	stEnd := pkEnd + stBytes
	return frodoSKLayout{
		SEnd:    sEnd,
		PKEnd:   pkEnd,
		STEnd:   stEnd,
		PKHEnd:  int32(lay.SKBytes),
		STBytes: stBytes,
	}, true
}

/*@
requires true
ensures  ok == validFrodoParamIDCore(id)
ensures  ok ==> 0 < fo.N && fo.N <= frodoCoreMaxN && 0 < fo.LenMu && fo.LenMu <= frodoCoreMaxMu && 0 < fo.LenSalt && fo.LenSalt <= frodoCoreMaxSalt
ensures  ok ==> 0 < fo.LenSeedSE && fo.LenSeedSE <= frodoCoreMaxSeedSE && 0 < fo.LenSS && fo.LenSS <= frodoCoreMaxSS && 0 < fo.LenPKH && fo.LenPKH <= frodoCoreMaxPKH
ensures  ok ==> fo.SEKBytes == fo.LenSeedSE+fo.LenSS && fo.SEKBytes <= frodoCoreMaxSeedSE+frodoCoreMaxSS && 0 < fo.CTBytes && fo.CTBytes <= frodoCoreMaxCTBytes
ensures  ok ==> fo.EncNoiseB == 2*(2*frodoCoreNBar*fo.N+frodoCoreNBarSq) && fo.EncNoiseB <= frodoCoreMaxEncNoiseB
ensures  ok ==> fo.KeyGenNoiseB == 4*frodoCoreNBar*fo.N && fo.KeyGenNoiseB <= frodoCoreMaxKeyGenNoiseB
ensures  !ok ==> fo.N == 0 && fo.CTBytes == 0 && fo.SEKBytes == 0
@*/

func computeFrodoFOPlanCore(id uint8) (fo frodoFOPlan, ok bool) {
	lay, valid := lookupFrodoParamLayoutCore(id)
	if !valid {
		return frodoFOPlan{}, false
	}
	n := int32(lay.N)
	lenSE := int32(lay.LenSeedSE)
	lenSS := int32(lay.LenSS)
	return frodoFOPlan{
		N:            n,
		LenMu:        int32(lay.LenMu),
		LenSalt:      int32(lay.LenSalt),
		LenSeedSE:    lenSE,
		LenSS:        lenSS,
		LenPKH:       int32(lay.LenPKH),
		SEKBytes:     lenSE + lenSS,
		CTBytes:      int32(lay.CTBytes),
		EncNoiseB:    2 * (2*frodoCoreNBar*n + frodoCoreNBarSq),
		KeyGenNoiseB: 4 * frodoCoreNBar * n,
	}, true
}

/*@
requires true
ensures  (ok && dBits == 16) ==> 0 < numEntries && numEntries <= frodoCoreMaxEntries && needBytes == 2*numEntries && needBytes <= byteLen
ensures  (ok && dBits == 15) ==> 0 < numEntries && numEntries <= frodoCoreMaxEntries && numEntries%8 == 0 && needBytes == (numEntries/8)*15 && needBytes <= byteLen
ensures  ok ==> (dBits == 15 || dBits == 16) && 0 < needBytes
ensures  !ok ==> needBytes == 0
@*/

func validateFrodoPackBoundsCore(dBits int, numEntries int, byteLen int) (needBytes int, ok bool) {
	if numEntries < 1 || numEntries > frodoCoreMaxEntries {
		return 0, false
	}
	if dBits == 16 {
		need := 2 * numEntries
		if byteLen < need {
			return 0, false
		}
		return need, true
	}
	if dBits == 15 {
		if numEntries%8 != 0 {
			return 0, false
		}
		need := (numEntries / 8) * 15
		if byteLen < need {
			return 0, false
		}
		return need, true
	}
	return 0, false
}

/*@
requires true
ensures  ok ==> validFrodoParamIDCore(id) && (extB == 2 || extB == 3 || extB == 4)
ensures  ok ==> 0 < shift && shift < 16 && frodoCoreNBarSq*extB <= muLen*8
ensures  !ok ==> extB == 0 && shift == 0
@*/

func validateFrodoMuEncodeBoundsCore(id uint8, muLen int) (extB int, shift int, ok bool) {
	lay, valid := lookupFrodoParamLayoutCore(id)
	if !valid || muLen < int(lay.LenMu) {
		return 0, 0, false
	}
	ext := int(lay.ExtBits)
	d := int(lay.DBits)
	return ext, d - ext, true
}

/*@
requires true
ensures  ok ==> validFrodoParamIDCore(id) && 0 < n && n <= frodoCoreMaxN && n%4 == 0 && 0 <= row && row+4 <= n && row%4 == 0
ensures  !ok ==> n == 0
@*/

func validateFrodoTileRowBoundsCore(id uint8, row int) (n int, ok bool) {
	lay, valid := lookupFrodoParamLayoutCore(id)
	if !valid {
		return 0, false
	}
	nv := int(lay.N)
	if row < 0 || row > nv-4 || row%4 != 0 {
		return 0, false
	}
	return nv, true
}
