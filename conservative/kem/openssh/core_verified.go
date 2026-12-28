package openssh

// Layer 1 Gobra-subset pure core for OpenSSH sntrup761x25519-sha512:
// key/seed/ciphertext/shared-secret length validation, deterministic seed
// splitting, public key and ciphertext packing/splitting, and SHA-512 combiner
// input buffer layout. Free of imports, locks, syscalls, clear(), range loops,
// and heap allocations.

const (
	opensshCoreSNTRUPPKSize      = 1158
	opensshCoreSNTRUPCTSize      = 1039
	opensshCoreSNTRUPSSSize      = 32
	opensshCoreX25519Size        = 32
	opensshCorePKSize            = 1190
	opensshCoreCTSize            = 1071
	opensshCoreSSSize            = 64
	opensshCoreSeedSize          = 32
	opensshCoreExpandedSeedSize  = 64
	opensshCoreEncapsSeedSize    = 64
	opensshCoreCombinerInputSize = 64
)

/*@
pure
decreases
@*/

func validOpenSSHPKLenCore(pkLen int) bool {
	return pkLen == opensshCorePKSize
}

/*@
pure
decreases
@*/

func validOpenSSHSeedLenCore(seedLen int) bool {
	return seedLen == opensshCoreSeedSize
}

/*@
pure
decreases
@*/

func validOpenSSHEncapsSeedLenCore(seedLen int) bool {
	return seedLen == opensshCoreEncapsSeedSize
}

/*@
requires true
ensures  ok == (ssLen == opensshCoreSSSize && ctLen == opensshCoreCTSize)
@*/

func validateOpenSSHEncapOutLensCore(ssLen int, ctLen int) (ok bool) {
	return ssLen == opensshCoreSSSize && ctLen == opensshCoreCTSize
}

/*@
requires true
ensures  ssOK == (ssLen == opensshCoreSSSize)
ensures  ctOK == (ctLen == opensshCoreCTSize)
@*/

func validateOpenSSHDecapLensCore(ssLen int, ctLen int) (ssOK bool, ctOK bool) {
	return ssLen == opensshCoreSSSize, ctLen == opensshCoreCTSize
}

/*@
requires acc(pqSeed) && acc(xSeed) && acc(expanded, 1/8)
ensures  acc(pqSeed) && acc(xSeed) && acc(expanded, 1/8)
ensures  forall k int :: 0 <= k && k < opensshCoreSeedSize ==> pqSeed[k] == expanded[k]
ensures  forall k int :: 0 <= k && k < opensshCoreX25519Size ==> xSeed[k] == expanded[opensshCoreSeedSize+k]
@*/

func splitOpenSSHExpandedSeedCore(pqSeed *[opensshCoreSeedSize]byte, xSeed *[opensshCoreX25519Size]byte, expanded *[opensshCoreExpandedSeedSize]byte) {
	//@ invariant 0 <= i && i <= opensshCoreSeedSize && acc(pqSeed) && acc(xSeed) && acc(expanded, 1/8)
	//@ invariant forall k int :: 0 <= k && k < i ==> pqSeed[k] == expanded[k]
	for i := 0; i < opensshCoreSeedSize; {
		pqSeed[i] = expanded[i]
		i++
	}
	//@ invariant 0 <= j && j <= opensshCoreX25519Size && acc(pqSeed) && acc(xSeed) && acc(expanded, 1/8)
	//@ invariant forall k int :: 0 <= k && k < opensshCoreSeedSize ==> pqSeed[k] == expanded[k]
	//@ invariant forall k int :: 0 <= k && k < j ==> xSeed[k] == expanded[opensshCoreSeedSize+k]
	for j := 0; j < opensshCoreX25519Size; {
		xSeed[j] = expanded[opensshCoreSeedSize+j]
		j++
	}
}

/*@
requires acc(dst)
requires forall k int :: 0 <= k && k < len(pqPK) ==> acc(&pqPK[k], 1/8)
requires forall k int :: 0 <= k && k < len(xPK) ==> acc(&xPK[k], 1/8)
ensures  acc(dst)
ensures  forall k int :: 0 <= k && k < len(pqPK) ==> acc(&pqPK[k], 1/8)
ensures  forall k int :: 0 <= k && k < len(xPK) ==> acc(&xPK[k], 1/8)
ensures  ok == (len(pqPK) == opensshCoreSNTRUPPKSize && len(xPK) == opensshCoreX25519Size)
ensures  ok ==> forall k int :: 0 <= k && k < opensshCoreSNTRUPPKSize ==> dst[k] == pqPK[k]
ensures  ok ==> forall k int :: 0 <= k && k < opensshCoreX25519Size ==> dst[opensshCoreSNTRUPPKSize+k] == xPK[k]
@*/

func packOpenSSHPublicKeyCore(dst *[opensshCorePKSize]byte, pqPK []byte, xPK []byte) (ok bool) {
	if len(pqPK) != opensshCoreSNTRUPPKSize || len(xPK) != opensshCoreX25519Size {
		return false
	}
	//@ invariant 0 <= i && i <= opensshCoreSNTRUPPKSize && acc(dst)
	//@ invariant forall k int :: 0 <= k && k < len(pqPK) ==> acc(&pqPK[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < len(xPK) ==> acc(&xPK[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < i ==> dst[k] == pqPK[k]
	for i := 0; i < opensshCoreSNTRUPPKSize; {
		dst[i] = pqPK[i]
		i++
	}
	//@ invariant 0 <= j && j <= opensshCoreX25519Size && acc(dst)
	//@ invariant forall k int :: 0 <= k && k < len(pqPK) ==> acc(&pqPK[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < len(xPK) ==> acc(&xPK[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < opensshCoreSNTRUPPKSize ==> dst[k] == pqPK[k]
	//@ invariant forall k int :: 0 <= k && k < j ==> dst[opensshCoreSNTRUPPKSize+k] == xPK[k]
	for j := 0; j < opensshCoreX25519Size; {
		dst[opensshCoreSNTRUPPKSize+j] = xPK[j]
		j++
	}
	return true
}

/*@
requires acc(pqDst) && acc(xDst)
requires forall k int :: 0 <= k && k < len(encoding) ==> acc(&encoding[k], 1/8)
ensures  acc(pqDst) && acc(xDst)
ensures  forall k int :: 0 <= k && k < len(encoding) ==> acc(&encoding[k], 1/8)
ensures  ok == (len(encoding) == opensshCorePKSize)
ensures  ok ==> forall k int :: 0 <= k && k < opensshCoreSNTRUPPKSize ==> pqDst[k] == encoding[k]
ensures  ok ==> forall k int :: 0 <= k && k < opensshCoreX25519Size ==> xDst[k] == encoding[opensshCoreSNTRUPPKSize+k]
@*/

func splitOpenSSHPublicKeyCore(pqDst *[opensshCoreSNTRUPPKSize]byte, xDst *[opensshCoreX25519Size]byte, encoding []byte) (ok bool) {
	if len(encoding) != opensshCorePKSize {
		return false
	}
	//@ invariant 0 <= i && i <= opensshCoreSNTRUPPKSize && acc(pqDst) && acc(xDst)
	//@ invariant forall k int :: 0 <= k && k < len(encoding) ==> acc(&encoding[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < i ==> pqDst[k] == encoding[k]
	for i := 0; i < opensshCoreSNTRUPPKSize; {
		pqDst[i] = encoding[i]
		i++
	}
	//@ invariant 0 <= j && j <= opensshCoreX25519Size && acc(pqDst) && acc(xDst)
	//@ invariant forall k int :: 0 <= k && k < len(encoding) ==> acc(&encoding[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < opensshCoreSNTRUPPKSize ==> pqDst[k] == encoding[k]
	//@ invariant forall k int :: 0 <= k && k < j ==> xDst[k] == encoding[opensshCoreSNTRUPPKSize+k]
	for j := 0; j < opensshCoreX25519Size; {
		xDst[j] = encoding[opensshCoreSNTRUPPKSize+j]
		j++
	}
	return true
}

/*@
requires acc(dst)
requires forall k int :: 0 <= k && k < len(pqCT) ==> acc(&pqCT[k], 1/8)
requires forall k int :: 0 <= k && k < len(xCT) ==> acc(&xCT[k], 1/8)
ensures  acc(dst)
ensures  forall k int :: 0 <= k && k < len(pqCT) ==> acc(&pqCT[k], 1/8)
ensures  forall k int :: 0 <= k && k < len(xCT) ==> acc(&xCT[k], 1/8)
ensures  ok == (len(pqCT) == opensshCoreSNTRUPCTSize && len(xCT) == opensshCoreX25519Size)
ensures  ok ==> forall k int :: 0 <= k && k < opensshCoreSNTRUPCTSize ==> dst[k] == pqCT[k]
ensures  ok ==> forall k int :: 0 <= k && k < opensshCoreX25519Size ==> dst[opensshCoreSNTRUPCTSize+k] == xCT[k]
@*/

func packOpenSSHCiphertextCore(dst *[opensshCoreCTSize]byte, pqCT []byte, xCT []byte) (ok bool) {
	if len(pqCT) != opensshCoreSNTRUPCTSize || len(xCT) != opensshCoreX25519Size {
		return false
	}
	//@ invariant 0 <= i && i <= opensshCoreSNTRUPCTSize && acc(dst)
	//@ invariant forall k int :: 0 <= k && k < len(pqCT) ==> acc(&pqCT[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < len(xCT) ==> acc(&xCT[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < i ==> dst[k] == pqCT[k]
	for i := 0; i < opensshCoreSNTRUPCTSize; {
		dst[i] = pqCT[i]
		i++
	}
	//@ invariant 0 <= j && j <= opensshCoreX25519Size && acc(dst)
	//@ invariant forall k int :: 0 <= k && k < len(pqCT) ==> acc(&pqCT[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < len(xCT) ==> acc(&xCT[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < opensshCoreSNTRUPCTSize ==> dst[k] == pqCT[k]
	//@ invariant forall k int :: 0 <= k && k < j ==> dst[opensshCoreSNTRUPCTSize+k] == xCT[k]
	for j := 0; j < opensshCoreX25519Size; {
		dst[opensshCoreSNTRUPCTSize+j] = xCT[j]
		j++
	}
	return true
}

/*@
requires acc(pqDst) && acc(xDst)
requires forall k int :: 0 <= k && k < len(ct) ==> acc(&ct[k], 1/8)
ensures  acc(pqDst) && acc(xDst)
ensures  forall k int :: 0 <= k && k < len(ct) ==> acc(&ct[k], 1/8)
ensures  ok == (len(ct) == opensshCoreCTSize)
ensures  ok ==> forall k int :: 0 <= k && k < opensshCoreSNTRUPCTSize ==> pqDst[k] == ct[k]
ensures  ok ==> forall k int :: 0 <= k && k < opensshCoreX25519Size ==> xDst[k] == ct[opensshCoreSNTRUPCTSize+k]
@*/

func splitOpenSSHCiphertextCore(pqDst *[opensshCoreSNTRUPCTSize]byte, xDst *[opensshCoreX25519Size]byte, ct []byte) (ok bool) {
	if len(ct) != opensshCoreCTSize {
		return false
	}
	//@ invariant 0 <= i && i <= opensshCoreSNTRUPCTSize && acc(pqDst) && acc(xDst)
	//@ invariant forall k int :: 0 <= k && k < len(ct) ==> acc(&ct[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < i ==> pqDst[k] == ct[k]
	for i := 0; i < opensshCoreSNTRUPCTSize; {
		pqDst[i] = ct[i]
		i++
	}
	//@ invariant 0 <= j && j <= opensshCoreX25519Size && acc(pqDst) && acc(xDst)
	//@ invariant forall k int :: 0 <= k && k < len(ct) ==> acc(&ct[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < opensshCoreSNTRUPCTSize ==> pqDst[k] == ct[k]
	//@ invariant forall k int :: 0 <= k && k < j ==> xDst[k] == ct[opensshCoreSNTRUPCTSize+k]
	for j := 0; j < opensshCoreX25519Size; {
		xDst[j] = ct[opensshCoreSNTRUPCTSize+j]
		j++
	}
	return true
}

/*@
requires acc(dst)
requires forall k int :: 0 <= k && k < len(pqSS) ==> acc(&pqSS[k], 1/8)
requires forall k int :: 0 <= k && k < len(xSS) ==> acc(&xSS[k], 1/8)
ensures  acc(dst)
ensures  forall k int :: 0 <= k && k < len(pqSS) ==> acc(&pqSS[k], 1/8)
ensures  forall k int :: 0 <= k && k < len(xSS) ==> acc(&xSS[k], 1/8)
ensures  ok == (len(pqSS) == opensshCoreSNTRUPSSSize && len(xSS) == opensshCoreX25519Size)
ensures  ok ==> forall k int :: 0 <= k && k < opensshCoreSNTRUPSSSize ==> dst[k] == pqSS[k]
ensures  ok ==> forall k int :: 0 <= k && k < opensshCoreX25519Size ==> dst[opensshCoreSNTRUPSSSize+k] == xSS[k]
@*/

func buildOpenSSHCombinerInputCore(dst *[opensshCoreCombinerInputSize]byte, pqSS []byte, xSS []byte) (ok bool) {
	if len(pqSS) != opensshCoreSNTRUPSSSize || len(xSS) != opensshCoreX25519Size {
		return false
	}
	//@ invariant 0 <= i && i <= opensshCoreSNTRUPSSSize && acc(dst)
	//@ invariant forall k int :: 0 <= k && k < len(pqSS) ==> acc(&pqSS[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < len(xSS) ==> acc(&xSS[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < i ==> (dst[k] == pqSS[k] && dst[opensshCoreSNTRUPSSSize+k] == xSS[k])
	for i := 0; i < opensshCoreSNTRUPSSSize; {
		dst[i] = pqSS[i]
		dst[opensshCoreSNTRUPSSSize+i] = xSS[i]
		i++
	}
	return true
}
