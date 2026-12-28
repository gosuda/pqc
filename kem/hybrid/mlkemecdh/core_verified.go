package mlkemecdh

// Layer 1 Gobra-subset pure core for draft-ietf-hpke-pq MLKEM768-P256 and MLKEM1024-P384:
// parameter layout lookup, key/ciphertext/seed size validation, hybrid public key and
// ciphertext packing, and SHA3-256 combiner input buffer layout with normative labels.
// Free of imports, locks, syscalls, clear(), range loops, and heap allocations.

const (
	hybridCoreParam768P256   uint8 = 1
	hybridCoreParam1024P384  uint8 = 2
	hybridCoreSeedSize             = 32
	hybridCoreSSSize               = 32
	hybridCoreMaxPKSize            = 1665
	hybridCoreMaxCTSize            = 1665
	hybridCoreMaxECDHSize          = 48
	hybridCoreMaxCombinerLen       = 288

	hybridCore768PQPKSize    = 1184
	hybridCore768PQCTSize    = 1088
	hybridCore768ECPointSize = 65
	hybridCore768ECDHSize    = 32
	hybridCore768PKSize      = 1249
	hybridCore768CTSize      = 1153
	hybridCore768EncSeedSize = 64
	hybridCore768LabelLen    = 13
	hybridCore768CombinerLen = 207

	hybridCore1024PQPKSize    = 1568
	hybridCore1024PQCTSize    = 1568
	hybridCore1024ECPointSize = 97
	hybridCore1024ECDHSize    = 48
	hybridCore1024PKSize      = 1665
	hybridCore1024CTSize      = 1665
	hybridCore1024EncSeedSize = 80
	hybridCore1024LabelLen    = 14
	hybridCore1024CombinerLen = 288
)

// hybridParamLayout holds fixed-width verified sizes for one ML-KEM + NIST ECDH hybrid suite.
type hybridParamLayout struct {
	ID           uint8
	PQPKSize     uint16
	PQCTSize     uint16
	ECPointSize  uint16
	ECDHSize     uint16
	PKSize       uint16
	CTSize       uint16
	EncSeedSize  uint16
	LabelLen     uint16
	CombinerSize uint16
}

// hybridCombinerArgs groups the four byte slices combined by SHA3-256.
type hybridCombinerArgs struct {
	SSPQ []byte
	SST  []byte
	CTT  []byte
	PKT  []byte
}

/*@
pure
decreases
@*/

func validHybridParamIDCore(id uint8) bool {
	return id == hybridCoreParam768P256 || id == hybridCoreParam1024P384
}

/*@
requires true
ensures  ok == validHybridParamIDCore(id)
ensures  ok ==> lay.ID == id
ensures  ok ==> (0 < lay.PQPKSize && lay.PQPKSize < lay.PKSize && lay.PQPKSize + lay.ECPointSize == lay.PKSize && lay.PKSize <= hybridCoreMaxPKSize)
ensures  ok ==> (0 < lay.PQCTSize && lay.PQCTSize < lay.CTSize && lay.PQCTSize + lay.ECPointSize == lay.CTSize && lay.CTSize <= hybridCoreMaxCTSize)
ensures  ok ==> (hybridCoreSSSize + lay.ECDHSize == lay.EncSeedSize && lay.ECDHSize <= hybridCoreMaxECDHSize)
ensures  ok ==> (hybridCoreSSSize + lay.ECDHSize + lay.ECPointSize + lay.ECPointSize + lay.LabelLen == lay.CombinerSize && lay.CombinerSize <= hybridCoreMaxCombinerLen)
ensures  !ok ==> (lay.PKSize == 0 && lay.CTSize == 0 && lay.CombinerSize == 0)
@*/

func lookupHybridLayoutCore(id uint8) (lay hybridParamLayout, ok bool) {
	if id == hybridCoreParam768P256 {
		return hybridParamLayout{
			ID:           id,
			PQPKSize:     hybridCore768PQPKSize,
			PQCTSize:     hybridCore768PQCTSize,
			ECPointSize:  hybridCore768ECPointSize,
			ECDHSize:     hybridCore768ECDHSize,
			PKSize:       hybridCore768PKSize,
			CTSize:       hybridCore768CTSize,
			EncSeedSize:  hybridCore768EncSeedSize,
			LabelLen:     hybridCore768LabelLen,
			CombinerSize: hybridCore768CombinerLen,
		}, true
	}
	if id == hybridCoreParam1024P384 {
		return hybridParamLayout{
			ID:           id,
			PQPKSize:     hybridCore1024PQPKSize,
			PQCTSize:     hybridCore1024PQCTSize,
			ECPointSize:  hybridCore1024ECPointSize,
			ECDHSize:     hybridCore1024ECDHSize,
			PKSize:       hybridCore1024PKSize,
			CTSize:       hybridCore1024CTSize,
			EncSeedSize:  hybridCore1024EncSeedSize,
			LabelLen:     hybridCore1024LabelLen,
			CombinerSize: hybridCore1024CombinerLen,
		}, true
	}
	return hybridParamLayout{}, false
}

/*@
requires true
ensures  ok ==> (validHybridParamIDCore(id) && 0 < pqPKSize && pqPKSize < pkSize && pkSize == pkLen && pkSize <= hybridCoreMaxPKSize)
ensures  !ok ==> (pqPKSize == 0 && pkSize == 0)
@*/

func validateHybridPublicKeyLenCore(id uint8, pkLen int) (pqPKSize int, pkSize int, ok bool) {
	lay, valid := lookupHybridLayoutCore(id)
	if !valid || pkLen != int(lay.PKSize) {
		return 0, 0, false
	}
	return int(lay.PQPKSize), int(lay.PKSize), true
}

/*@
requires true
ensures  ok ==> (validHybridParamIDCore(id) && ssLen == hybridCoreSSSize && 0 < pqCTSize && pqCTSize < ctSize && ctSize == ctLen && ctSize <= hybridCoreMaxCTSize)
ensures  !ok ==> (pqCTSize == 0 && ctSize == 0)
@*/

func validateHybridEncapOutLensCore(id uint8, ssLen int, ctLen int) (pqCTSize int, ctSize int, ok bool) {
	lay, valid := lookupHybridLayoutCore(id)
	if !valid || ssLen != hybridCoreSSSize || ctLen != int(lay.CTSize) {
		return 0, 0, false
	}
	return int(lay.PQCTSize), int(lay.CTSize), true
}

/*@
requires true
ensures  !validHybridParamIDCore(id) ==> (!ssOK && !ctOK && pqCTSize == 0)
ensures  (validHybridParamIDCore(id) && ctOK) ==> (0 < pqCTSize && pqCTSize < ctLen && ctLen <= hybridCoreMaxCTSize)
@*/

func validateHybridDecapLensCore(id uint8, ssLen int, ctLen int) (ssOK bool, ctOK bool, pqCTSize int) {
	lay, valid := lookupHybridLayoutCore(id)
	if !valid {
		return false, false, 0
	}
	ssOK = ssLen == hybridCoreSSSize
	ctOK = ctLen == int(lay.CTSize)
	if !ctOK {
		return ssOK, false, 0
	}
	return ssOK, true, int(lay.PQCTSize)
}

/*@
requires acc(dst)
requires forall k int :: 0 <= k && k < len(pqPK) ==> acc(&pqPK[k], 1/8)
requires forall k int :: 0 <= k && k < len(tPK) ==> acc(&tPK[k], 1/8)
ensures  acc(dst)
ensures  forall k int :: 0 <= k && k < len(pqPK) ==> acc(&pqPK[k], 1/8)
ensures  forall k int :: 0 <= k && k < len(tPK) ==> acc(&tPK[k], 1/8)
ensures  ok == (len(pqPK) == hybridCore768PQPKSize && len(tPK) == hybridCore768ECPointSize)
ensures  ok ==> (n == hybridCore768PKSize && forall k int :: 0 <= k && k < hybridCore768PQPKSize ==> dst[k] == pqPK[k])
ensures  ok ==> forall k int :: 0 <= k && k < hybridCore768ECPointSize ==> dst[hybridCore768PQPKSize+k] == tPK[k]
ensures  !ok ==> n == 0
@*/

func packHybrid768PKCore(dst *[hybridCoreMaxPKSize]byte, pqPK []byte, tPK []byte) (n int, ok bool) {
	if len(pqPK) != hybridCore768PQPKSize || len(tPK) != hybridCore768ECPointSize {
		return 0, false
	}
	//@ invariant 0 <= i && i <= hybridCore768PQPKSize && acc(dst)
	//@ invariant forall k int :: 0 <= k && k < len(pqPK) ==> acc(&pqPK[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < len(tPK) ==> acc(&tPK[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < i ==> dst[k] == pqPK[k]
	for i := 0; i < hybridCore768PQPKSize; {
		dst[i] = pqPK[i]
		i++
	}
	//@ invariant 0 <= j && j <= hybridCore768ECPointSize && acc(dst)
	//@ invariant forall k int :: 0 <= k && k < len(pqPK) ==> acc(&pqPK[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < len(tPK) ==> acc(&tPK[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < hybridCore768PQPKSize ==> dst[k] == pqPK[k]
	//@ invariant forall k int :: 0 <= k && k < j ==> dst[hybridCore768PQPKSize+k] == tPK[k]
	for j := 0; j < hybridCore768ECPointSize; {
		dst[hybridCore768PQPKSize+j] = tPK[j]
		j++
	}
	return hybridCore768PKSize, true
}

/*@
requires acc(dst)
requires forall k int :: 0 <= k && k < len(pqPK) ==> acc(&pqPK[k], 1/8)
requires forall k int :: 0 <= k && k < len(tPK) ==> acc(&tPK[k], 1/8)
ensures  acc(dst)
ensures  forall k int :: 0 <= k && k < len(pqPK) ==> acc(&pqPK[k], 1/8)
ensures  forall k int :: 0 <= k && k < len(tPK) ==> acc(&tPK[k], 1/8)
ensures  ok == (len(pqPK) == hybridCore1024PQPKSize && len(tPK) == hybridCore1024ECPointSize)
ensures  ok ==> (n == hybridCore1024PKSize && forall k int :: 0 <= k && k < hybridCore1024PQPKSize ==> dst[k] == pqPK[k])
ensures  ok ==> forall k int :: 0 <= k && k < hybridCore1024ECPointSize ==> dst[hybridCore1024PQPKSize+k] == tPK[k]
ensures  !ok ==> n == 0
@*/

func packHybrid1024PKCore(dst *[hybridCoreMaxPKSize]byte, pqPK []byte, tPK []byte) (n int, ok bool) {
	if len(pqPK) != hybridCore1024PQPKSize || len(tPK) != hybridCore1024ECPointSize {
		return 0, false
	}
	//@ invariant 0 <= i && i <= hybridCore1024PQPKSize && acc(dst)
	//@ invariant forall k int :: 0 <= k && k < len(pqPK) ==> acc(&pqPK[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < len(tPK) ==> acc(&tPK[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < i ==> dst[k] == pqPK[k]
	for i := 0; i < hybridCore1024PQPKSize; {
		dst[i] = pqPK[i]
		i++
	}
	//@ invariant 0 <= j && j <= hybridCore1024ECPointSize && acc(dst)
	//@ invariant forall k int :: 0 <= k && k < len(pqPK) ==> acc(&pqPK[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < len(tPK) ==> acc(&tPK[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < hybridCore1024PQPKSize ==> dst[k] == pqPK[k]
	//@ invariant forall k int :: 0 <= k && k < j ==> dst[hybridCore1024PQPKSize+k] == tPK[k]
	for j := 0; j < hybridCore1024ECPointSize; {
		dst[hybridCore1024PQPKSize+j] = tPK[j]
		j++
	}
	return hybridCore1024PKSize, true
}

/*@
requires acc(dst)
requires forall k int :: 0 <= k && k < len(pqPK) ==> acc(&pqPK[k], 1/8)
requires forall k int :: 0 <= k && k < len(tPK) ==> acc(&tPK[k], 1/8)
ensures  acc(dst)
ensures  forall k int :: 0 <= k && k < len(pqPK) ==> acc(&pqPK[k], 1/8)
ensures  forall k int :: 0 <= k && k < len(tPK) ==> acc(&tPK[k], 1/8)
ensures  ok ==> (validHybridParamIDCore(id) && n == len(pqPK) + len(tPK) && n <= hybridCoreMaxPKSize)
ensures  ok ==> forall k int :: 0 <= k && k < len(pqPK) ==> dst[k] == pqPK[k]
ensures  ok ==> forall k int :: 0 <= k && k < len(tPK) ==> dst[len(pqPK)+k] == tPK[k]
ensures  !ok ==> n == 0
@*/

func packHybridPublicKeyCore(dst *[hybridCoreMaxPKSize]byte, id uint8, pqPK []byte, tPK []byte) (n int, ok bool) {
	if id == hybridCoreParam768P256 {
		return packHybrid768PKCore(dst, pqPK, tPK)
	}
	if id == hybridCoreParam1024P384 {
		return packHybrid1024PKCore(dst, pqPK, tPK)
	}
	return 0, false
}

/*@
requires forall k int :: 0 <= k && k < len(dst) ==> acc(&dst[k])
requires forall k int :: 0 <= k && k < len(ctPQ) ==> acc(&ctPQ[k], 1/8)
requires forall k int :: 0 <= k && k < len(ctT) ==> acc(&ctT[k], 1/8)
ensures  forall k int :: 0 <= k && k < len(dst) ==> acc(&dst[k])
ensures  forall k int :: 0 <= k && k < len(ctPQ) ==> acc(&ctPQ[k], 1/8)
ensures  forall k int :: 0 <= k && k < len(ctT) ==> acc(&ctT[k], 1/8)
ensures  ok == (len(ctPQ) == hybridCore768PQCTSize && len(ctT) == hybridCore768ECPointSize && len(dst) >= hybridCore768CTSize)
ensures  ok ==> (n == hybridCore768CTSize && forall k int :: 0 <= k && k < hybridCore768PQCTSize ==> dst[k] == ctPQ[k])
ensures  ok ==> forall k int :: 0 <= k && k < hybridCore768ECPointSize ==> dst[hybridCore768PQCTSize+k] == ctT[k]
ensures  !ok ==> n == 0
@*/

func packHybrid768CTCore(dst []byte, ctPQ []byte, ctT []byte) (n int, ok bool) {
	if len(ctPQ) != hybridCore768PQCTSize || len(ctT) != hybridCore768ECPointSize || len(dst) < hybridCore768CTSize {
		return 0, false
	}
	//@ invariant 0 <= i && i <= hybridCore768PQCTSize
	//@ invariant forall k int :: 0 <= k && k < len(dst) ==> acc(&dst[k])
	//@ invariant forall k int :: 0 <= k && k < len(ctPQ) ==> acc(&ctPQ[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < len(ctT) ==> acc(&ctT[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < i ==> dst[k] == ctPQ[k]
	for i := 0; i < hybridCore768PQCTSize; {
		dst[i] = ctPQ[i]
		i++
	}
	//@ invariant 0 <= j && j <= hybridCore768ECPointSize
	//@ invariant forall k int :: 0 <= k && k < len(dst) ==> acc(&dst[k])
	//@ invariant forall k int :: 0 <= k && k < len(ctPQ) ==> acc(&ctPQ[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < len(ctT) ==> acc(&ctT[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < hybridCore768PQCTSize ==> dst[k] == ctPQ[k]
	//@ invariant forall k int :: 0 <= k && k < j ==> dst[hybridCore768PQCTSize+k] == ctT[k]
	for j := 0; j < hybridCore768ECPointSize; {
		dst[hybridCore768PQCTSize+j] = ctT[j]
		j++
	}
	return hybridCore768CTSize, true
}

/*@
requires forall k int :: 0 <= k && k < len(dst) ==> acc(&dst[k])
requires forall k int :: 0 <= k && k < len(ctPQ) ==> acc(&ctPQ[k], 1/8)
requires forall k int :: 0 <= k && k < len(ctT) ==> acc(&ctT[k], 1/8)
ensures  forall k int :: 0 <= k && k < len(dst) ==> acc(&dst[k])
ensures  forall k int :: 0 <= k && k < len(ctPQ) ==> acc(&ctPQ[k], 1/8)
ensures  forall k int :: 0 <= k && k < len(ctT) ==> acc(&ctT[k], 1/8)
ensures  ok == (len(ctPQ) == hybridCore1024PQCTSize && len(ctT) == hybridCore1024ECPointSize && len(dst) >= hybridCore1024CTSize)
ensures  ok ==> (n == hybridCore1024CTSize && forall k int :: 0 <= k && k < hybridCore1024PQCTSize ==> dst[k] == ctPQ[k])
ensures  ok ==> forall k int :: 0 <= k && k < hybridCore1024ECPointSize ==> dst[hybridCore1024PQCTSize+k] == ctT[k]
ensures  !ok ==> n == 0
@*/

func packHybrid1024CTCore(dst []byte, ctPQ []byte, ctT []byte) (n int, ok bool) {
	if len(ctPQ) != hybridCore1024PQCTSize || len(ctT) != hybridCore1024ECPointSize || len(dst) < hybridCore1024CTSize {
		return 0, false
	}
	//@ invariant 0 <= i && i <= hybridCore1024PQCTSize
	//@ invariant forall k int :: 0 <= k && k < len(dst) ==> acc(&dst[k])
	//@ invariant forall k int :: 0 <= k && k < len(ctPQ) ==> acc(&ctPQ[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < len(ctT) ==> acc(&ctT[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < i ==> dst[k] == ctPQ[k]
	for i := 0; i < hybridCore1024PQCTSize; {
		dst[i] = ctPQ[i]
		i++
	}
	//@ invariant 0 <= j && j <= hybridCore1024ECPointSize
	//@ invariant forall k int :: 0 <= k && k < len(dst) ==> acc(&dst[k])
	//@ invariant forall k int :: 0 <= k && k < len(ctPQ) ==> acc(&ctPQ[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < len(ctT) ==> acc(&ctT[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < hybridCore1024PQCTSize ==> dst[k] == ctPQ[k]
	//@ invariant forall k int :: 0 <= k && k < j ==> dst[hybridCore1024PQCTSize+k] == ctT[k]
	for j := 0; j < hybridCore1024ECPointSize; {
		dst[hybridCore1024PQCTSize+j] = ctT[j]
		j++
	}
	return hybridCore1024CTSize, true
}

/*@
requires forall k int :: 0 <= k && k < len(dst) ==> acc(&dst[k])
requires forall k int :: 0 <= k && k < len(ctPQ) ==> acc(&ctPQ[k], 1/8)
requires forall k int :: 0 <= k && k < len(ctT) ==> acc(&ctT[k], 1/8)
ensures  forall k int :: 0 <= k && k < len(dst) ==> acc(&dst[k])
ensures  forall k int :: 0 <= k && k < len(ctPQ) ==> acc(&ctPQ[k], 1/8)
ensures  forall k int :: 0 <= k && k < len(ctT) ==> acc(&ctT[k], 1/8)
ensures  ok ==> (validHybridParamIDCore(id) && n == len(ctPQ) + len(ctT) && n <= len(dst) && n <= hybridCoreMaxCTSize)
ensures  ok ==> forall k int :: 0 <= k && k < len(ctPQ) ==> dst[k] == ctPQ[k]
ensures  ok ==> forall k int :: 0 <= k && k < len(ctT) ==> dst[len(ctPQ)+k] == ctT[k]
ensures  !ok ==> n == 0
@*/

func packHybridCiphertextCore(dst []byte, id uint8, ctPQ []byte, ctT []byte) (n int, ok bool) {
	if id == hybridCoreParam768P256 {
		return packHybrid768CTCore(dst, ctPQ, ctT)
	}
	if id == hybridCoreParam1024P384 {
		return packHybrid1024CTCore(dst, ctPQ, ctT)
	}
	return 0, false
}

/*@
requires acc(dst)
ensures  acc(dst) && dst[194] == 0x4D && dst[206] == 0x36
ensures  forall k int :: 0 <= k && k < 194 ==> dst[k] == old(dst[k])
@*/

func writeHybrid768LabelCore(dst *[hybridCoreMaxCombinerLen]byte) {
	// "MLKEM768-P256"
	dst[194] = 0x4D
	dst[195] = 0x4C
	dst[196] = 0x4B
	dst[197] = 0x45
	dst[198] = 0x4D
	dst[199] = 0x37
	dst[200] = 0x36
	dst[201] = 0x38
	dst[202] = 0x2D
	dst[203] = 0x50
	dst[204] = 0x32
	dst[205] = 0x35
	dst[206] = 0x36
}

/*@
requires acc(dst)
ensures  acc(dst) && dst[274] == 0x4D && dst[287] == 0x34
ensures  forall k int :: 0 <= k && k < 274 ==> dst[k] == old(dst[k])
@*/

func writeHybrid1024LabelCore(dst *[hybridCoreMaxCombinerLen]byte) {
	// "MLKEM1024-P384"
	dst[274] = 0x4D
	dst[275] = 0x4C
	dst[276] = 0x4B
	dst[277] = 0x45
	dst[278] = 0x4D
	dst[279] = 0x31
	dst[280] = 0x30
	dst[281] = 0x32
	dst[282] = 0x34
	dst[283] = 0x2D
	dst[284] = 0x50
	dst[285] = 0x33
	dst[286] = 0x38
	dst[287] = 0x34
}

/*@
requires acc(dst)
requires sstLen == 32 || sstLen == 48
requires len(args.SSPQ) == 32 && len(args.SST) == sstLen
requires forall k int :: 0 <= k && k < len(args.SSPQ) ==> acc(&args.SSPQ[k], 1/8)
requires forall k int :: 0 <= k && k < len(args.SST) ==> acc(&args.SST[k], 1/8)
ensures  acc(dst)
ensures  forall k int :: 0 <= k && k < len(args.SSPQ) ==> acc(&args.SSPQ[k], 1/8)
ensures  forall k int :: 0 <= k && k < len(args.SST) ==> acc(&args.SST[k], 1/8)
ensures  forall k int :: 0 <= k && k < 32 ==> dst[k] == args.SSPQ[k]
ensures  forall k int :: 0 <= k && k < sstLen ==> dst[32+k] == args.SST[k]
@*/

func copyHybridSecretsCore(dst *[hybridCoreMaxCombinerLen]byte, args hybridCombinerArgs, sstLen int) {
	ssPQ := args.SSPQ
	ssT := args.SST
	if sstLen < 0 || sstLen > 48 || len(ssPQ) < 32 || len(ssT) < sstLen {
		return
	}
	//@ invariant 0 <= i && i <= 32 && acc(dst)
	//@ invariant forall k int :: 0 <= k && k < len(ssPQ) ==> acc(&ssPQ[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < i ==> dst[k] == ssPQ[k]
	for i := 0; i < 32; {
		dst[i] = ssPQ[i]
		i++
	}
	//@ invariant 0 <= j && j <= sstLen && acc(dst)
	//@ invariant forall k int :: 0 <= k && k < len(ssPQ) ==> acc(&ssPQ[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < len(ssT) ==> acc(&ssT[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < 32 ==> dst[k] == ssPQ[k]
	//@ invariant forall k int :: 0 <= k && k < j ==> dst[32+k] == ssT[k]
	for j := 0; j < sstLen; {
		dst[32+j] = ssT[j]
		j++
	}
}

/*@
requires acc(dst)
requires (ctOff == 64 && ptLen == 65) || (ctOff == 80 && ptLen == 97)
requires len(args.CTT) == ptLen && len(args.PKT) == ptLen
requires forall k int :: 0 <= k && k < len(args.CTT) ==> acc(&args.CTT[k], 1/8)
requires forall k int :: 0 <= k && k < len(args.PKT) ==> acc(&args.PKT[k], 1/8)
ensures  acc(dst)
ensures  forall k int :: 0 <= k && k < len(args.CTT) ==> acc(&args.CTT[k], 1/8)
ensures  forall k int :: 0 <= k && k < len(args.PKT) ==> acc(&args.PKT[k], 1/8)
ensures  forall k int :: 0 <= k && k < ctOff ==> dst[k] == old(dst[k])
ensures  forall k int :: 0 <= k && k < ptLen ==> dst[ctOff+k] == args.CTT[k]
ensures  forall k int :: 0 <= k && k < ptLen ==> dst[ctOff+ptLen+k] == args.PKT[k]
@*/

func copyHybridPointsCore(dst *[hybridCoreMaxCombinerLen]byte, args hybridCombinerArgs, ctOff int, ptLen int) {
	ctT := args.CTT
	pkT := args.PKT
	if ctOff < 0 || ctOff > 80 || ptLen < 0 || ptLen > 97 || len(ctT) < ptLen || len(pkT) < ptLen {
		return
	}
	//@ invariant 0 <= m && m <= ptLen && acc(dst)
	//@ invariant forall k int :: 0 <= k && k < len(ctT) ==> acc(&ctT[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < ctOff ==> dst[k] == old(dst[k])
	//@ invariant forall k int :: 0 <= k && k < m ==> dst[ctOff+k] == ctT[k]
	for m := 0; m < ptLen; {
		dst[ctOff+m] = ctT[m]
		m++
	}
	pkOff := ctOff + ptLen
	//@ invariant 0 <= p && p <= ptLen && pkOff == ctOff + ptLen && acc(dst)
	//@ invariant forall k int :: 0 <= k && k < len(ctT) ==> acc(&ctT[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < len(pkT) ==> acc(&pkT[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < ctOff ==> dst[k] == old(dst[k])
	//@ invariant forall k int :: 0 <= k && k < ptLen ==> dst[ctOff+k] == ctT[k]
	//@ invariant forall k int :: 0 <= k && k < p ==> dst[pkOff+k] == pkT[k]
	for p := 0; p < ptLen; {
		dst[pkOff+p] = pkT[p]
		p++
	}
}

/*@
requires acc(dst)
requires forall k int :: 0 <= k && k < len(args.SSPQ) ==> acc(&args.SSPQ[k], 1/8)
requires forall k int :: 0 <= k && k < len(args.SST) ==> acc(&args.SST[k], 1/8)
requires forall k int :: 0 <= k && k < len(args.CTT) ==> acc(&args.CTT[k], 1/8)
requires forall k int :: 0 <= k && k < len(args.PKT) ==> acc(&args.PKT[k], 1/8)
ensures  acc(dst)
ensures  forall k int :: 0 <= k && k < len(args.SSPQ) ==> acc(&args.SSPQ[k], 1/8)
ensures  forall k int :: 0 <= k && k < len(args.SST) ==> acc(&args.SST[k], 1/8)
ensures  forall k int :: 0 <= k && k < len(args.CTT) ==> acc(&args.CTT[k], 1/8)
ensures  forall k int :: 0 <= k && k < len(args.PKT) ==> acc(&args.PKT[k], 1/8)
ensures  ok == (len(args.SSPQ) == 32 && len(args.SST) == 32 && len(args.CTT) == 65 && len(args.PKT) == 65)
ensures  ok ==> (n == hybridCore768CombinerLen && dst[194] == 0x4D && dst[206] == 0x36)
ensures  ok ==> forall k int :: 0 <= k && k < 32 ==> (dst[k] == args.SSPQ[k] && dst[32+k] == args.SST[k])
ensures  ok ==> forall k int :: 0 <= k && k < 65 ==> (dst[64+k] == args.CTT[k] && dst[129+k] == args.PKT[k])
ensures  !ok ==> n == 0
@*/

func buildHybrid768CombinerCore(dst *[hybridCoreMaxCombinerLen]byte, args hybridCombinerArgs) (n int, ok bool) {
	if len(args.SSPQ) != 32 || len(args.SST) != 32 || len(args.CTT) != 65 || len(args.PKT) != 65 {
		return 0, false
	}
	copyHybridSecretsCore(dst, args, 32)
	copyHybridPointsCore(dst, args, 64, 65)
	writeHybrid768LabelCore(dst)
	return hybridCore768CombinerLen, true
}

/*@
requires acc(dst)
requires forall k int :: 0 <= k && k < len(args.SSPQ) ==> acc(&args.SSPQ[k], 1/8)
requires forall k int :: 0 <= k && k < len(args.SST) ==> acc(&args.SST[k], 1/8)
requires forall k int :: 0 <= k && k < len(args.CTT) ==> acc(&args.CTT[k], 1/8)
requires forall k int :: 0 <= k && k < len(args.PKT) ==> acc(&args.PKT[k], 1/8)
ensures  acc(dst)
ensures  forall k int :: 0 <= k && k < len(args.SSPQ) ==> acc(&args.SSPQ[k], 1/8)
ensures  forall k int :: 0 <= k && k < len(args.SST) ==> acc(&args.SST[k], 1/8)
ensures  forall k int :: 0 <= k && k < len(args.CTT) ==> acc(&args.CTT[k], 1/8)
ensures  forall k int :: 0 <= k && k < len(args.PKT) ==> acc(&args.PKT[k], 1/8)
ensures  ok == (len(args.SSPQ) == 32 && len(args.SST) == 48 && len(args.CTT) == 97 && len(args.PKT) == 97)
ensures  ok ==> (n == hybridCore1024CombinerLen && dst[274] == 0x4D && dst[287] == 0x34)
ensures  ok ==> forall k int :: 0 <= k && k < 32 ==> dst[k] == args.SSPQ[k]
ensures  ok ==> forall k int :: 0 <= k && k < 48 ==> dst[32+k] == args.SST[k]
ensures  ok ==> forall k int :: 0 <= k && k < 97 ==> (dst[80+k] == args.CTT[k] && dst[177+k] == args.PKT[k])
ensures  !ok ==> n == 0
@*/

func buildHybrid1024CombinerCore(dst *[hybridCoreMaxCombinerLen]byte, args hybridCombinerArgs) (n int, ok bool) {
	if len(args.SSPQ) != 32 || len(args.SST) != 48 || len(args.CTT) != 97 || len(args.PKT) != 97 {
		return 0, false
	}
	copyHybridSecretsCore(dst, args, 48)
	copyHybridPointsCore(dst, args, 80, 97)
	writeHybrid1024LabelCore(dst)
	return hybridCore1024CombinerLen, true
}

/*@
requires acc(dst)
requires forall k int :: 0 <= k && k < len(args.SSPQ) ==> acc(&args.SSPQ[k], 1/8)
requires forall k int :: 0 <= k && k < len(args.SST) ==> acc(&args.SST[k], 1/8)
requires forall k int :: 0 <= k && k < len(args.CTT) ==> acc(&args.CTT[k], 1/8)
requires forall k int :: 0 <= k && k < len(args.PKT) ==> acc(&args.PKT[k], 1/8)
ensures  acc(dst)
ensures  forall k int :: 0 <= k && k < len(args.SSPQ) ==> acc(&args.SSPQ[k], 1/8)
ensures  forall k int :: 0 <= k && k < len(args.SST) ==> acc(&args.SST[k], 1/8)
ensures  forall k int :: 0 <= k && k < len(args.CTT) ==> acc(&args.CTT[k], 1/8)
ensures  forall k int :: 0 <= k && k < len(args.PKT) ==> acc(&args.PKT[k], 1/8)
ensures  (ok && id == hybridCoreParam768P256) ==> (n == hybridCore768CombinerLen && len(args.SST) == 32 && len(args.CTT) == 65 && len(args.PKT) == 65)
ensures  (ok && id == hybridCoreParam1024P384) ==> (n == hybridCore1024CombinerLen && len(args.SST) == 48 && len(args.CTT) == 97 && len(args.PKT) == 97)
ensures  ok ==> (n <= hybridCoreMaxCombinerLen && len(args.SSPQ) == hybridCoreSSSize && ((len(args.SST) == 32 && len(args.CTT) == 65 && len(args.PKT) == 65) || (len(args.SST) == 48 && len(args.CTT) == 97 && len(args.PKT) == 97)))
ensures  ok ==> forall k int :: 0 <= k && k < hybridCoreSSSize ==> dst[k] == args.SSPQ[k]
ensures  ok ==> forall k int :: 0 <= k && k < len(args.SST) ==> dst[hybridCoreSSSize+k] == args.SST[k]
ensures  ok ==> forall k int :: 0 <= k && k < len(args.CTT) ==> dst[hybridCoreSSSize+len(args.SST)+k] == args.CTT[k]
ensures  ok ==> forall k int :: 0 <= k && k < len(args.PKT) ==> dst[hybridCoreSSSize+len(args.SST)+len(args.CTT)+k] == args.PKT[k]
ensures  !ok ==> n == 0
@*/

func buildHybridCombinerInputCore(dst *[hybridCoreMaxCombinerLen]byte, id uint8, args hybridCombinerArgs) (n int, ok bool) {
	if id == hybridCoreParam768P256 {
		return buildHybrid768CombinerCore(dst, args)
	}
	if id == hybridCoreParam1024P384 {
		return buildHybrid1024CombinerCore(dst, args)
	}
	return 0, false
}
