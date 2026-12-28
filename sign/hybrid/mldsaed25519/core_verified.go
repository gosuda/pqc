package mldsaed25519

// Layer 1 Gobra-subset pure core for RFC 10073 LAMPS composite ML-DSA-65+Ed25519:
// key, seed, signature, and context/option size validation, expanded seed splitting,
// composite M' message representative encoding, and public-key/signature packing.
// Free of imports, locks, syscalls, clear(), range loops, and heap allocations.

const (
	comp25519SeedSize         = 32
	comp25519PQSeedSize       = 32
	comp25519EdSeedSize       = 32
	comp25519ExpandedSeedSize = 64
	comp25519PQPKSize         = 1952
	comp25519EdPKSize         = 32
	comp25519PKSize           = 1984
	comp25519PQSigSize        = 3309
	comp25519EdSigSize        = 64
	comp25519SigSize          = 3373

	comp25519PrefixLen       = 32
	comp25519LabelLen        = 30
	comp25519MaxCtxLen       = 255
	comp25519PreHashSize     = 64
	comp25519MPrimeHeaderLen = 63
	comp25519MPrimeMinLen    = 127
	comp25519MPrimeMaxLen    = 382
)

/*@
pure
decreases
@*/

func validComposite25519PKLenCore(pkLen int) bool {
	return pkLen == comp25519PKSize
}

/*@
pure
decreases
@*/

func validComposite25519SigLenCore(sigLen int) bool {
	return sigLen == comp25519SigSize
}

/*@
pure
decreases
@*/

func validComposite25519SeedLenCore(seedLen int) bool {
	return seedLen == comp25519SeedSize
}

/*@
requires true
ensures  ok == (0 <= ctxLen && ctxLen <= comp25519MaxCtxLen && !externalMu && preHashID == 0 && hashID == 0)
@*/

func validateComposite25519OptionCore(ctxLen int, externalMu bool, preHashID uint8, hashID uint8) (ok bool) {
	if ctxLen < 0 || ctxLen > comp25519MaxCtxLen {
		return false
	}
	if externalMu || preHashID != 0 || hashID != 0 {
		return false
	}
	return true
}

/*@
requires true
ensures  compOK == (pqSeedLen == comp25519PQSeedSize && edSeedLen == comp25519EdSeedSize)
ensures  hasRoot == (compOK && rootSeedLen == comp25519SeedSize)
@*/

func validateComposite25519SeedsCore(pqSeedLen int, edSeedLen int, rootSeedLen int) (compOK bool, hasRoot bool) {
	if pqSeedLen != comp25519PQSeedSize || edSeedLen != comp25519EdSeedSize {
		return false, false
	}
	return true, rootSeedLen == comp25519SeedSize
}

/*@
requires true
ensures  ok == (sigLen == comp25519SigSize)
ensures  ok ==> (pqEnd == comp25519PQSigSize && totalEnd == comp25519SigSize && pqEnd + comp25519EdSigSize == totalEnd)
ensures  !ok ==> (pqEnd == 0 && totalEnd == 0)
@*/

func validateComposite25519SigSplitCore(sigLen int) (pqEnd int, totalEnd int, ok bool) {
	if !validComposite25519SigLenCore(sigLen) {
		return 0, 0, false
	}
	return comp25519PQSigSize, comp25519SigSize, true
}

/*@
requires acc(dst)
ensures  acc(dst)
ensures  dst[0] == 0 && dst[1] == comp25519LabelLen && n == comp25519LabelLen
@*/

func encodeComposite25519LabelLenCore(dst *[2]byte) (n int) {
	dst[0] = 0
	dst[1] = comp25519LabelLen
	return comp25519LabelLen
}

/*@
requires acc(pqSeed) && acc(edSeed) && acc(expanded, 1/8)
ensures  acc(pqSeed) && acc(edSeed) && acc(expanded, 1/8)
ensures  forall k int :: 0 <= k && k < comp25519PQSeedSize ==> pqSeed[k] == expanded[k]
ensures  forall k int :: 0 <= k && k < comp25519EdSeedSize ==> edSeed[k] == expanded[comp25519PQSeedSize+k]
@*/

func splitComposite25519ExpandedSeedCore(pqSeed *[comp25519PQSeedSize]byte, edSeed *[comp25519EdSeedSize]byte, expanded *[comp25519ExpandedSeedSize]byte) {
	//@ invariant 0 <= i && i <= comp25519PQSeedSize && acc(pqSeed) && acc(edSeed) && acc(expanded, 1/8)
	//@ invariant forall k int :: 0 <= k && k < i ==> pqSeed[k] == expanded[k]
	for i := 0; i < comp25519PQSeedSize; {
		pqSeed[i] = expanded[i]
		i++
	}
	//@ invariant 0 <= j && j <= comp25519EdSeedSize && acc(pqSeed) && acc(edSeed) && acc(expanded, 1/8)
	//@ invariant forall k int :: 0 <= k && k < comp25519PQSeedSize ==> pqSeed[k] == expanded[k]
	//@ invariant forall k int :: 0 <= k && k < j ==> edSeed[k] == expanded[comp25519PQSeedSize+k]
	for j := 0; j < comp25519EdSeedSize; {
		edSeed[j] = expanded[comp25519PQSeedSize+j]
		j++
	}
}

/*@
requires acc(dst)
requires forall k int :: 0 <= k && k < len(pqPK) ==> acc(&pqPK[k], 1/8)
requires forall k int :: 0 <= k && k < len(edPK) ==> acc(&edPK[k], 1/8)
ensures  acc(dst)
ensures  forall k int :: 0 <= k && k < len(pqPK) ==> acc(&pqPK[k], 1/8)
ensures  forall k int :: 0 <= k && k < len(edPK) ==> acc(&edPK[k], 1/8)
ensures  ok == (len(pqPK) == comp25519PQPKSize && len(edPK) == comp25519EdPKSize)
ensures  ok ==> forall k int :: 0 <= k && k < comp25519PQPKSize ==> dst[k] == pqPK[k]
ensures  ok ==> forall k int :: 0 <= k && k < comp25519EdPKSize ==> dst[comp25519PQPKSize+k] == edPK[k]
@*/

func packComposite25519PublicKeyCore(dst *[comp25519PKSize]byte, pqPK []byte, edPK []byte) (ok bool) {
	if len(pqPK) != comp25519PQPKSize || len(edPK) != comp25519EdPKSize {
		return false
	}
	//@ invariant 0 <= i && i <= comp25519PQPKSize && acc(dst)
	//@ invariant forall k int :: 0 <= k && k < len(pqPK) ==> acc(&pqPK[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < len(edPK) ==> acc(&edPK[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < i ==> dst[k] == pqPK[k]
	for i := 0; i < comp25519PQPKSize; {
		dst[i] = pqPK[i]
		i++
	}
	//@ invariant 0 <= j && j <= comp25519EdPKSize && acc(dst)
	//@ invariant forall k int :: 0 <= k && k < len(pqPK) ==> acc(&pqPK[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < len(edPK) ==> acc(&edPK[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < comp25519PQPKSize ==> dst[k] == pqPK[k]
	//@ invariant forall k int :: 0 <= k && k < j ==> dst[comp25519PQPKSize+k] == edPK[k]
	for j := 0; j < comp25519EdPKSize; {
		dst[comp25519PQPKSize+j] = edPK[j]
		j++
	}
	return true
}

/*@
requires forall k int :: 0 <= k && k < len(dst) ==> acc(&dst[k])
requires forall k int :: 0 <= k && k < len(pqSig) ==> acc(&pqSig[k], 1/8)
requires forall k int :: 0 <= k && k < len(edSig) ==> acc(&edSig[k], 1/8)
ensures  forall k int :: 0 <= k && k < len(dst) ==> acc(&dst[k])
ensures  forall k int :: 0 <= k && k < len(pqSig) ==> acc(&pqSig[k], 1/8)
ensures  forall k int :: 0 <= k && k < len(edSig) ==> acc(&edSig[k], 1/8)
ensures  ok == (len(dst) == comp25519SigSize && len(pqSig) == comp25519PQSigSize && len(edSig) == comp25519EdSigSize)
ensures  ok ==> forall k int :: 0 <= k && k < comp25519PQSigSize ==> dst[k] == pqSig[k]
ensures  ok ==> forall k int :: 0 <= k && k < comp25519EdSigSize ==> dst[comp25519PQSigSize+k] == edSig[k]
@*/

func packComposite25519SigCore(dst []byte, pqSig []byte, edSig []byte) (ok bool) {
	if len(dst) != comp25519SigSize || len(pqSig) != comp25519PQSigSize || len(edSig) != comp25519EdSigSize {
		return false
	}
	//@ invariant 0 <= i && i <= comp25519PQSigSize
	//@ invariant forall k int :: 0 <= k && k < len(dst) ==> acc(&dst[k])
	//@ invariant forall k int :: 0 <= k && k < len(pqSig) ==> acc(&pqSig[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < len(edSig) ==> acc(&edSig[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < i ==> dst[k] == pqSig[k]
	for i := 0; i < comp25519PQSigSize; {
		dst[i] = pqSig[i]
		i++
	}
	//@ invariant 0 <= j && j <= comp25519EdSigSize
	//@ invariant forall k int :: 0 <= k && k < len(dst) ==> acc(&dst[k])
	//@ invariant forall k int :: 0 <= k && k < len(pqSig) ==> acc(&pqSig[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < len(edSig) ==> acc(&edSig[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < comp25519PQSigSize ==> dst[k] == pqSig[k]
	//@ invariant forall k int :: 0 <= k && k < j ==> dst[comp25519PQSigSize+k] == edSig[k]
	for j := 0; j < comp25519EdSigSize; {
		dst[comp25519PQSigSize+j] = edSig[j]
		j++
	}
	return true
}

/*@
requires acc(dst) && acc(prefix, 1/8) && acc(lbl, 1/8)
requires forall k int :: 0 <= k && k < len(ctxBytes) ==> acc(&ctxBytes[k], 1/8)
ensures  acc(dst) && acc(prefix, 1/8) && acc(lbl, 1/8)
ensures  forall k int :: 0 <= k && k < len(ctxBytes) ==> acc(&ctxBytes[k], 1/8)
ensures  ok == (len(ctxBytes) <= comp25519MaxCtxLen)
ensures  ok ==> (ctxEnd == comp25519MPrimeHeaderLen + len(ctxBytes) && comp25519MPrimeHeaderLen <= ctxEnd && ctxEnd <= comp25519MPrimeMaxLen - comp25519PreHashSize)
ensures  ok ==> dst[comp25519PrefixLen+comp25519LabelLen] == byte(len(ctxBytes))
ensures  ok ==> forall k int :: 0 <= k && k < comp25519PrefixLen ==> dst[k] == prefix[k]
ensures  ok ==> forall k int :: 0 <= k && k < comp25519LabelLen ==> dst[comp25519PrefixLen+k] == lbl[k]
ensures  ok ==> forall k int :: 0 <= k && k < len(ctxBytes) ==> dst[comp25519MPrimeHeaderLen+k] == ctxBytes[k]
ensures  !ok ==> ctxEnd == 0
@*/

func encodeComposite25519HeaderCore(dst *[comp25519MPrimeMaxLen]byte, prefix *[comp25519PrefixLen]byte, lbl *[comp25519LabelLen]byte, ctxBytes []byte) (ctxEnd int, ok bool) {
	cLen := len(ctxBytes)
	if cLen > comp25519MaxCtxLen {
		return 0, false
	}
	//@ invariant 0 <= i && i <= comp25519PrefixLen && acc(dst) && acc(prefix, 1/8) && acc(lbl, 1/8)
	//@ invariant forall k int :: 0 <= k && k < len(ctxBytes) ==> acc(&ctxBytes[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < i ==> dst[k] == prefix[k]
	for i := 0; i < comp25519PrefixLen; {
		dst[i] = prefix[i]
		i++
	}
	//@ invariant 0 <= j && j <= comp25519LabelLen && acc(dst) && acc(prefix, 1/8) && acc(lbl, 1/8)
	//@ invariant forall k int :: 0 <= k && k < len(ctxBytes) ==> acc(&ctxBytes[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < comp25519PrefixLen ==> dst[k] == prefix[k]
	//@ invariant forall k int :: 0 <= k && k < j ==> dst[comp25519PrefixLen+k] == lbl[k]
	for j := 0; j < comp25519LabelLen; {
		dst[comp25519PrefixLen+j] = lbl[j]
		j++
	}
	dst[comp25519PrefixLen+comp25519LabelLen] = byte(cLen)
	//@ invariant 0 <= m && m <= cLen && acc(dst) && acc(prefix, 1/8) && acc(lbl, 1/8)
	//@ invariant forall k int :: 0 <= k && k < len(ctxBytes) ==> acc(&ctxBytes[k], 1/8)
	//@ invariant dst[comp25519PrefixLen+comp25519LabelLen] == byte(cLen)
	//@ invariant forall k int :: 0 <= k && k < comp25519PrefixLen ==> dst[k] == prefix[k]
	//@ invariant forall k int :: 0 <= k && k < comp25519LabelLen ==> dst[comp25519PrefixLen+k] == lbl[k]
	//@ invariant forall k int :: 0 <= k && k < m ==> dst[comp25519MPrimeHeaderLen+k] == ctxBytes[k]
	for m := 0; m < cLen; {
		dst[comp25519MPrimeHeaderLen+m] = ctxBytes[m]
		m++
	}
	return comp25519MPrimeHeaderLen + cLen, true
}

/*@
requires acc(dst) && acc(digest, 1/8)
ensures  acc(dst) && acc(digest, 1/8)
ensures  ok == (comp25519MPrimeHeaderLen <= ctxEnd && ctxEnd <= comp25519MPrimeMaxLen - comp25519PreHashSize)
ensures  ok ==> (totalLen == ctxEnd + comp25519PreHashSize && comp25519MPrimeMinLen <= totalLen && totalLen <= comp25519MPrimeMaxLen)
ensures  ok ==> forall k int :: 0 <= k && k < ctxEnd ==> dst[k] == old(dst[k])
ensures  ok ==> forall k int :: 0 <= k && k < comp25519PreHashSize ==> dst[ctxEnd+k] == digest[k]
ensures  !ok ==> totalLen == 0
@*/

func appendComposite25519DigestCore(dst *[comp25519MPrimeMaxLen]byte, ctxEnd int, digest *[comp25519PreHashSize]byte) (totalLen int, ok bool) {
	if ctxEnd < comp25519MPrimeHeaderLen || ctxEnd > comp25519MPrimeMaxLen-comp25519PreHashSize {
		return 0, false
	}
	//@ invariant 0 <= p && p <= comp25519PreHashSize && acc(dst) && acc(digest, 1/8)
	//@ invariant forall k int :: 0 <= k && k < ctxEnd ==> dst[k] == old(dst[k])
	//@ invariant forall k int :: 0 <= k && k < p ==> dst[ctxEnd+k] == digest[k]
	for p := 0; p < comp25519PreHashSize; {
		dst[ctxEnd+p] = digest[p]
		p++
	}
	return ctxEnd + comp25519PreHashSize, true
}
