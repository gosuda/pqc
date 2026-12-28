package xwing

// Layer 1 Gobra-subset pure core for X-Wing (MLKEM768-X25519):
// key/seed/ciphertext/shared-secret size validation, layout packing and splitting,
// and SHA3-256 combiner input buffer layout with normative 6-byte domain label.
// Free of imports, locks, syscalls, clear(), range loops, and heap allocations.

const (
	xwingCoreSeedSize          = 32
	xwingCorePQSeedSize        = 64
	xwingCoreExpandedSeedSize  = 96
	xwingCorePQPKSize          = 1184
	xwingCoreX25519Size        = 32
	xwingCorePKSize            = 1216
	xwingCorePQCTSize          = 1088
	xwingCoreCTSize            = 1120
	xwingCoreSSSize            = 32
	xwingCoreEncSeedSize       = 64
	xwingCoreLabelSize         = 6
	xwingCoreCombinerInputSize = 134

	xwingCoreLabel0 byte = 0x5C // '\'
	xwingCoreLabel1 byte = 0x2E // '.'
	xwingCoreLabel2 byte = 0x2F // '/'
	xwingCoreLabel3 byte = 0x2F // '/'
	xwingCoreLabel4 byte = 0x5E // '^'
	xwingCoreLabel5 byte = 0x5C // '\'
)

/*@
pure
decreases
@*/

func validXWingPKLenCore(pkLen int) bool {
	return pkLen == xwingCorePKSize
}

/*@
pure
decreases
@*/

func validXWingSeedLenCore(seedLen int) bool {
	return seedLen == xwingCoreSeedSize
}

/*@
pure
decreases
@*/

func validXWingEncapSeedLenCore(seedLen int) bool {
	return seedLen == xwingCoreEncSeedSize
}

/*@
requires true
ensures  ok == (ssLen == xwingCoreSSSize && ctLen == xwingCoreCTSize)
@*/

func validateXWingEncapOutLensCore(ssLen int, ctLen int) (ok bool) {
	return ssLen == xwingCoreSSSize && ctLen == xwingCoreCTSize
}

/*@
requires true
ensures  ssOK == (ssLen == xwingCoreSSSize)
ensures  ctOK == (ctLen == xwingCoreCTSize)
@*/

func validateXWingDecapLensCore(ssLen int, ctLen int) (ssOK bool, ctOK bool) {
	return ssLen == xwingCoreSSSize, ctLen == xwingCoreCTSize
}

/*@
requires acc(dst)
requires forall k int :: 0 <= k && k < len(pqPK) ==> acc(&pqPK[k], 1/8)
requires forall k int :: 0 <= k && k < len(xPK) ==> acc(&xPK[k], 1/8)
ensures  acc(dst)
ensures  forall k int :: 0 <= k && k < len(pqPK) ==> acc(&pqPK[k], 1/8)
ensures  forall k int :: 0 <= k && k < len(xPK) ==> acc(&xPK[k], 1/8)
ensures  ok == (len(pqPK) == xwingCorePQPKSize && len(xPK) == xwingCoreX25519Size)
ensures  ok ==> forall k int :: 0 <= k && k < xwingCorePQPKSize ==> dst[k] == pqPK[k]
ensures  ok ==> forall k int :: 0 <= k && k < xwingCoreX25519Size ==> dst[xwingCorePQPKSize+k] == xPK[k]
@*/

func packXWingPublicKeyCore(dst *[xwingCorePKSize]byte, pqPK []byte, xPK []byte) (ok bool) {
	if len(pqPK) != xwingCorePQPKSize || len(xPK) != xwingCoreX25519Size {
		return false
	}
	//@ invariant 0 <= i && i <= xwingCorePQPKSize && acc(dst)
	//@ invariant forall k int :: 0 <= k && k < len(pqPK) ==> acc(&pqPK[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < len(xPK) ==> acc(&xPK[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < i ==> dst[k] == pqPK[k]
	for i := 0; i < xwingCorePQPKSize; {
		dst[i] = pqPK[i]
		i++
	}
	//@ invariant 0 <= j && j <= xwingCoreX25519Size && acc(dst)
	//@ invariant forall k int :: 0 <= k && k < len(pqPK) ==> acc(&pqPK[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < len(xPK) ==> acc(&xPK[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < xwingCorePQPKSize ==> dst[k] == pqPK[k]
	//@ invariant forall k int :: 0 <= k && k < j ==> dst[xwingCorePQPKSize+k] == xPK[k]
	for j := 0; j < xwingCoreX25519Size; {
		dst[xwingCorePQPKSize+j] = xPK[j]
		j++
	}
	return true
}

/*@
requires acc(pqSeed) && acc(xSeed) && acc(expanded, 1/8)
ensures  acc(pqSeed) && acc(xSeed) && acc(expanded, 1/8)
ensures  forall k int :: 0 <= k && k < xwingCorePQSeedSize ==> pqSeed[k] == expanded[k]
ensures  forall k int :: 0 <= k && k < xwingCoreX25519Size ==> xSeed[k] == expanded[xwingCorePQSeedSize+k]
@*/

func splitXWingExpandedSeedCore(pqSeed *[xwingCorePQSeedSize]byte, xSeed *[xwingCoreX25519Size]byte, expanded *[xwingCoreExpandedSeedSize]byte) {
	//@ invariant 0 <= i && i <= xwingCorePQSeedSize && acc(pqSeed) && acc(xSeed) && acc(expanded, 1/8)
	//@ invariant forall k int :: 0 <= k && k < i ==> pqSeed[k] == expanded[k]
	for i := 0; i < xwingCorePQSeedSize; {
		pqSeed[i] = expanded[i]
		i++
	}
	//@ invariant 0 <= j && j <= xwingCoreX25519Size && acc(pqSeed) && acc(xSeed) && acc(expanded, 1/8)
	//@ invariant forall k int :: 0 <= k && k < xwingCorePQSeedSize ==> pqSeed[k] == expanded[k]
	//@ invariant forall k int :: 0 <= k && k < j ==> xSeed[k] == expanded[xwingCorePQSeedSize+k]
	for j := 0; j < xwingCoreX25519Size; {
		xSeed[j] = expanded[xwingCorePQSeedSize+j]
		j++
	}
}

/*@
requires acc(dst)
requires forall k int :: 0 <= k && k < len(ctPQ) ==> acc(&ctPQ[k], 1/8)
requires forall k int :: 0 <= k && k < len(ctX) ==> acc(&ctX[k], 1/8)
ensures  acc(dst)
ensures  forall k int :: 0 <= k && k < len(ctPQ) ==> acc(&ctPQ[k], 1/8)
ensures  forall k int :: 0 <= k && k < len(ctX) ==> acc(&ctX[k], 1/8)
ensures  ok == (len(ctPQ) == xwingCorePQCTSize && len(ctX) == xwingCoreX25519Size)
ensures  ok ==> forall k int :: 0 <= k && k < xwingCorePQCTSize ==> dst[k] == ctPQ[k]
ensures  ok ==> forall k int :: 0 <= k && k < xwingCoreX25519Size ==> dst[xwingCorePQCTSize+k] == ctX[k]
@*/

func packXWingCiphertextCore(dst *[xwingCoreCTSize]byte, ctPQ []byte, ctX []byte) (ok bool) {
	if len(ctPQ) != xwingCorePQCTSize || len(ctX) != xwingCoreX25519Size {
		return false
	}
	//@ invariant 0 <= i && i <= xwingCorePQCTSize && acc(dst)
	//@ invariant forall k int :: 0 <= k && k < len(ctPQ) ==> acc(&ctPQ[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < len(ctX) ==> acc(&ctX[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < i ==> dst[k] == ctPQ[k]
	for i := 0; i < xwingCorePQCTSize; {
		dst[i] = ctPQ[i]
		i++
	}
	//@ invariant 0 <= j && j <= xwingCoreX25519Size && acc(dst)
	//@ invariant forall k int :: 0 <= k && k < len(ctPQ) ==> acc(&ctPQ[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < len(ctX) ==> acc(&ctX[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < xwingCorePQCTSize ==> dst[k] == ctPQ[k]
	//@ invariant forall k int :: 0 <= k && k < j ==> dst[xwingCorePQCTSize+k] == ctX[k]
	for j := 0; j < xwingCoreX25519Size; {
		dst[xwingCorePQCTSize+j] = ctX[j]
		j++
	}
	return true
}

// xwingCombinerArgs groups the 4 32-byte inputs for the X-Wing SHA3-256 combiner.
type xwingCombinerArgs struct {
	SSPQ []byte
	SSX  []byte
	CTX  []byte
	PKX  []byte
}

/*@
requires acc(dst)
requires forall k int :: 0 <= k && k < len(args.SSPQ) ==> acc(&args.SSPQ[k], 1/8)
requires forall k int :: 0 <= k && k < len(args.SSX) ==> acc(&args.SSX[k], 1/8)
requires forall k int :: 0 <= k && k < len(args.CTX) ==> acc(&args.CTX[k], 1/8)
requires forall k int :: 0 <= k && k < len(args.PKX) ==> acc(&args.PKX[k], 1/8)
ensures  acc(dst)
ensures  forall k int :: 0 <= k && k < len(args.SSPQ) ==> acc(&args.SSPQ[k], 1/8)
ensures  forall k int :: 0 <= k && k < len(args.SSX) ==> acc(&args.SSX[k], 1/8)
ensures  forall k int :: 0 <= k && k < len(args.CTX) ==> acc(&args.CTX[k], 1/8)
ensures  forall k int :: 0 <= k && k < len(args.PKX) ==> acc(&args.PKX[k], 1/8)
ensures  ok == (len(args.SSPQ) == 32 && len(args.SSX) == 32 && len(args.CTX) == 32 && len(args.PKX) == 32)
ensures  ok ==> forall k int :: 0 <= k && k < 32 ==> dst[k] == args.SSPQ[k]
ensures  ok ==> forall k int :: 0 <= k && k < 32 ==> dst[32+k] == args.SSX[k]
ensures  ok ==> forall k int :: 0 <= k && k < 32 ==> dst[64+k] == args.CTX[k]
ensures  ok ==> forall k int :: 0 <= k && k < 32 ==> dst[96+k] == args.PKX[k]
ensures  ok ==> (dst[128] == xwingCoreLabel0 && dst[129] == xwingCoreLabel1 && dst[130] == xwingCoreLabel2 && dst[131] == xwingCoreLabel3 && dst[132] == xwingCoreLabel4 && dst[133] == xwingCoreLabel5)
@*/

func buildXWingCombinerInputCore(dst *[xwingCoreCombinerInputSize]byte, args xwingCombinerArgs) (ok bool) {
	ssPQ := args.SSPQ
	ssX := args.SSX
	ctX := args.CTX
	pkX := args.PKX
	if len(ssPQ) != 32 || len(ssX) != 32 || len(ctX) != 32 || len(pkX) != 32 {
		return false
	}
	//@ invariant 0 <= i && i <= 32 && acc(dst)
	//@ invariant forall k int :: 0 <= k && k < len(ssPQ) ==> acc(&ssPQ[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < len(ssX) ==> acc(&ssX[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < len(ctX) ==> acc(&ctX[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < len(pkX) ==> acc(&pkX[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < i ==> (dst[k] == ssPQ[k] && dst[32+k] == ssX[k] && dst[64+k] == ctX[k] && dst[96+k] == pkX[k])
	for i := 0; i < 32; {
		dst[i] = ssPQ[i]
		dst[32+i] = ssX[i]
		dst[64+i] = ctX[i]
		dst[96+i] = pkX[i]
		i++
	}
	dst[128] = xwingCoreLabel0
	dst[129] = xwingCoreLabel1
	dst[130] = xwingCoreLabel2
	dst[131] = xwingCoreLabel3
	dst[132] = xwingCoreLabel4
	dst[133] = xwingCoreLabel5
	return true
}
