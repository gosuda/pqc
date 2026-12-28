package mldsaed448

// Layer 1 Gobra-subset pure core for RFC 10073 LAMPS composite ML-DSA-87+Ed448:
// key, seed, signature, and context/option size validation, expanded seed splitting,
// composite M' message representative encoding, and public-key/signature packing.
// Free of imports, locks, syscalls, clear(), range loops, and heap allocations.

const (
	comp448SeedSize         = 32
	comp448PQSeedSize       = 32
	comp448EdSeedSize       = 57
	comp448ExpandedSeedSize = 89
	comp448PQPKSize         = 2592
	comp448EdPKSize         = 57
	comp448PKSize           = 2649
	comp448PQSigSize        = 4627
	comp448EdSigSize        = 114
	comp448SigSize          = 4741

	comp448PrefixLen       = 32
	comp448LabelLen        = 30
	comp448MaxCtxLen       = 255
	comp448PreHashSize     = 64
	comp448MPrimeHeaderLen = 63
	comp448MPrimeMinLen    = 127
	comp448MPrimeMaxLen    = 382
)

/*@
pure
decreases
@*/

func validComposite448PKLenCore(pkLen int) bool {
	return pkLen == comp448PKSize
}

/*@
pure
decreases
@*/

func validComposite448SigLenCore(sigLen int) bool {
	return sigLen == comp448SigSize
}

/*@
pure
decreases
@*/

func validComposite448SeedLenCore(seedLen int) bool {
	return seedLen == comp448SeedSize
}

/*@
requires true
ensures  ok == (0 <= ctxLen && ctxLen <= comp448MaxCtxLen && !externalMu && preHashID == 0 && hashID == 0)
@*/

func validateComposite448OptionCore(ctxLen int, externalMu bool, preHashID uint8, hashID uint8) (ok bool) {
	if ctxLen < 0 || ctxLen > comp448MaxCtxLen {
		return false
	}
	if externalMu || preHashID != 0 || hashID != 0 {
		return false
	}
	return true
}

/*@
requires true
ensures  compOK == (pqSeedLen == comp448PQSeedSize && edSeedLen == comp448EdSeedSize)
ensures  hasRoot == (compOK && rootSeedLen == comp448SeedSize)
@*/

func validateComposite448SeedsCore(pqSeedLen int, edSeedLen int, rootSeedLen int) (compOK bool, hasRoot bool) {
	if pqSeedLen != comp448PQSeedSize || edSeedLen != comp448EdSeedSize {
		return false, false
	}
	return true, rootSeedLen == comp448SeedSize
}

/*@
requires acc(dst)
ensures  acc(dst)
ensures  dst[0] == 0 && dst[1] == comp448LabelLen && n == comp448LabelLen
@*/

func encodeComposite448LabelLenCore(dst *[2]byte) (n int) {
	dst[0] = 0
	dst[1] = comp448LabelLen
	return comp448LabelLen
}

/*@
requires acc(pqSeed) && acc(edSeed) && acc(expanded, 1/8)
ensures  acc(pqSeed) && acc(edSeed) && acc(expanded, 1/8)
ensures  forall k int :: 0 <= k && k < comp448PQSeedSize ==> pqSeed[k] == expanded[k]
ensures  forall k int :: 0 <= k && k < comp448EdSeedSize ==> edSeed[k] == expanded[comp448PQSeedSize+k]
@*/

func splitComposite448ExpandedSeedCore(pqSeed *[comp448PQSeedSize]byte, edSeed *[comp448EdSeedSize]byte, expanded *[comp448ExpandedSeedSize]byte) {
	//@ invariant 0 <= i && i <= comp448PQSeedSize && acc(pqSeed) && acc(edSeed) && acc(expanded, 1/8)
	//@ invariant forall k int :: 0 <= k && k < i ==> pqSeed[k] == expanded[k]
	for i := 0; i < comp448PQSeedSize; {
		pqSeed[i] = expanded[i]
		i++
	}
	//@ invariant 0 <= j && j <= comp448EdSeedSize && acc(pqSeed) && acc(edSeed) && acc(expanded, 1/8)
	//@ invariant forall k int :: 0 <= k && k < comp448PQSeedSize ==> pqSeed[k] == expanded[k]
	//@ invariant forall k int :: 0 <= k && k < j ==> edSeed[k] == expanded[comp448PQSeedSize+k]
	for j := 0; j < comp448EdSeedSize; {
		edSeed[j] = expanded[comp448PQSeedSize+j]
		j++
	}
}

/*@
requires acc(edPK)
requires forall k int :: 0 <= k && k < len(encoding) ==> acc(&encoding[k], 1/8)
ensures  acc(edPK)
ensures  forall k int :: 0 <= k && k < len(encoding) ==> acc(&encoding[k], 1/8)
ensures  ok == (len(encoding) == comp448PKSize)
ensures  ok ==> forall k int :: 0 <= k && k < comp448EdPKSize ==> edPK[k] == encoding[comp448PQPKSize+k]
@*/

func splitComposite448EdPKCore(edPK *[comp448EdPKSize]byte, encoding []byte) (ok bool) {
	if len(encoding) != comp448PKSize {
		return false
	}
	//@ invariant 0 <= i && i <= comp448EdPKSize && acc(edPK)
	//@ invariant forall k int :: 0 <= k && k < len(encoding) ==> acc(&encoding[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < i ==> edPK[k] == encoding[comp448PQPKSize+k]
	for i := 0; i < comp448EdPKSize; {
		edPK[i] = encoding[comp448PQPKSize+i]
		i++
	}
	return true
}

/*@
requires acc(edSig)
requires forall k int :: 0 <= k && k < len(sig) ==> acc(&sig[k], 1/8)
ensures  acc(edSig)
ensures  forall k int :: 0 <= k && k < len(sig) ==> acc(&sig[k], 1/8)
ensures  ok == (len(sig) == comp448SigSize)
ensures  ok ==> forall k int :: 0 <= k && k < comp448EdSigSize ==> edSig[k] == sig[comp448PQSigSize+k]
@*/

func splitComposite448EdSigCore(edSig *[comp448EdSigSize]byte, sig []byte) (ok bool) {
	if len(sig) != comp448SigSize {
		return false
	}
	//@ invariant 0 <= i && i <= comp448EdSigSize && acc(edSig)
	//@ invariant forall k int :: 0 <= k && k < len(sig) ==> acc(&sig[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < i ==> edSig[k] == sig[comp448PQSigSize+k]
	for i := 0; i < comp448EdSigSize; {
		edSig[i] = sig[comp448PQSigSize+i]
		i++
	}
	return true
}

/*@
requires acc(dst)
requires forall k int :: 0 <= k && k < len(pqPK) ==> acc(&pqPK[k], 1/8)
requires forall k int :: 0 <= k && k < len(edPK) ==> acc(&edPK[k], 1/8)
ensures  acc(dst)
ensures  forall k int :: 0 <= k && k < len(pqPK) ==> acc(&pqPK[k], 1/8)
ensures  forall k int :: 0 <= k && k < len(edPK) ==> acc(&edPK[k], 1/8)
ensures  ok == (len(pqPK) == comp448PQPKSize && len(edPK) == comp448EdPKSize)
ensures  ok ==> forall k int :: 0 <= k && k < comp448PQPKSize ==> dst[k] == pqPK[k]
ensures  ok ==> forall k int :: 0 <= k && k < comp448EdPKSize ==> dst[comp448PQPKSize+k] == edPK[k]
@*/

func packComposite448PublicKeyCore(dst *[comp448PKSize]byte, pqPK []byte, edPK []byte) (ok bool) {
	if len(pqPK) != comp448PQPKSize || len(edPK) != comp448EdPKSize {
		return false
	}
	//@ invariant 0 <= i && i <= comp448PQPKSize && acc(dst)
	//@ invariant forall k int :: 0 <= k && k < len(pqPK) ==> acc(&pqPK[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < len(edPK) ==> acc(&edPK[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < i ==> dst[k] == pqPK[k]
	for i := 0; i < comp448PQPKSize; {
		dst[i] = pqPK[i]
		i++
	}
	//@ invariant 0 <= j && j <= comp448EdPKSize && acc(dst)
	//@ invariant forall k int :: 0 <= k && k < len(pqPK) ==> acc(&pqPK[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < len(edPK) ==> acc(&edPK[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < comp448PQPKSize ==> dst[k] == pqPK[k]
	//@ invariant forall k int :: 0 <= k && k < j ==> dst[comp448PQPKSize+k] == edPK[k]
	for j := 0; j < comp448EdPKSize; {
		dst[comp448PQPKSize+j] = edPK[j]
		j++
	}
	return true
}

/*@
requires forall k int :: 0 <= k && k < len(dst) ==> acc(&dst[k])
requires forall k int :: 0 <= k && k < len(pqSig) ==> acc(&pqSig[k], 1/8)
requires acc(edSig, 1/8)
ensures  forall k int :: 0 <= k && k < len(dst) ==> acc(&dst[k])
ensures  forall k int :: 0 <= k && k < len(pqSig) ==> acc(&pqSig[k], 1/8)
ensures  acc(edSig, 1/8)
ensures  ok == (len(dst) == comp448SigSize && len(pqSig) == comp448PQSigSize)
ensures  ok ==> forall k int :: 0 <= k && k < comp448PQSigSize ==> dst[k] == pqSig[k]
ensures  ok ==> forall k int :: 0 <= k && k < comp448EdSigSize ==> dst[comp448PQSigSize+k] == edSig[k]
@*/

func packComposite448SigCore(dst []byte, pqSig []byte, edSig *[comp448EdSigSize]byte) (ok bool) {
	if len(dst) != comp448SigSize || len(pqSig) != comp448PQSigSize {
		return false
	}
	//@ invariant 0 <= i && i <= comp448PQSigSize
	//@ invariant forall k int :: 0 <= k && k < len(dst) ==> acc(&dst[k])
	//@ invariant forall k int :: 0 <= k && k < len(pqSig) ==> acc(&pqSig[k], 1/8)
	//@ invariant acc(edSig, 1/8)
	//@ invariant forall k int :: 0 <= k && k < i ==> dst[k] == pqSig[k]
	for i := 0; i < comp448PQSigSize; {
		dst[i] = pqSig[i]
		i++
	}
	//@ invariant 0 <= j && j <= comp448EdSigSize
	//@ invariant forall k int :: 0 <= k && k < len(dst) ==> acc(&dst[k])
	//@ invariant forall k int :: 0 <= k && k < len(pqSig) ==> acc(&pqSig[k], 1/8)
	//@ invariant acc(edSig, 1/8)
	//@ invariant forall k int :: 0 <= k && k < comp448PQSigSize ==> dst[k] == pqSig[k]
	//@ invariant forall k int :: 0 <= k && k < j ==> dst[comp448PQSigSize+k] == edSig[k]
	for j := 0; j < comp448EdSigSize; {
		dst[comp448PQSigSize+j] = edSig[j]
		j++
	}
	return true
}

/*@
requires acc(dst) && acc(prefix, 1/8) && acc(lbl, 1/8)
requires forall k int :: 0 <= k && k < len(ctxBytes) ==> acc(&ctxBytes[k], 1/8)
ensures  acc(dst) && acc(prefix, 1/8) && acc(lbl, 1/8)
ensures  forall k int :: 0 <= k && k < len(ctxBytes) ==> acc(&ctxBytes[k], 1/8)
ensures  ok == (len(ctxBytes) <= comp448MaxCtxLen)
ensures  ok ==> (ctxEnd == comp448MPrimeHeaderLen + len(ctxBytes) && comp448MPrimeHeaderLen <= ctxEnd && ctxEnd <= comp448MPrimeMaxLen - comp448PreHashSize)
ensures  ok ==> dst[comp448PrefixLen+comp448LabelLen] == byte(len(ctxBytes))
ensures  ok ==> forall k int :: 0 <= k && k < comp448PrefixLen ==> dst[k] == prefix[k]
ensures  ok ==> forall k int :: 0 <= k && k < comp448LabelLen ==> dst[comp448PrefixLen+k] == lbl[k]
ensures  ok ==> forall k int :: 0 <= k && k < len(ctxBytes) ==> dst[comp448MPrimeHeaderLen+k] == ctxBytes[k]
ensures  !ok ==> ctxEnd == 0
@*/

func encodeComposite448HeaderCore(dst *[comp448MPrimeMaxLen]byte, prefix *[comp448PrefixLen]byte, lbl *[comp448LabelLen]byte, ctxBytes []byte) (ctxEnd int, ok bool) {
	cLen := len(ctxBytes)
	if cLen > comp448MaxCtxLen {
		return 0, false
	}
	//@ invariant 0 <= i && i <= comp448PrefixLen && acc(dst) && acc(prefix, 1/8) && acc(lbl, 1/8)
	//@ invariant forall k int :: 0 <= k && k < len(ctxBytes) ==> acc(&ctxBytes[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < i ==> dst[k] == prefix[k]
	for i := 0; i < comp448PrefixLen; {
		dst[i] = prefix[i]
		i++
	}
	//@ invariant 0 <= j && j <= comp448LabelLen && acc(dst) && acc(prefix, 1/8) && acc(lbl, 1/8)
	//@ invariant forall k int :: 0 <= k && k < len(ctxBytes) ==> acc(&ctxBytes[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < comp448PrefixLen ==> dst[k] == prefix[k]
	//@ invariant forall k int :: 0 <= k && k < j ==> dst[comp448PrefixLen+k] == lbl[k]
	for j := 0; j < comp448LabelLen; {
		dst[comp448PrefixLen+j] = lbl[j]
		j++
	}
	dst[comp448PrefixLen+comp448LabelLen] = byte(cLen)
	//@ invariant 0 <= m && m <= cLen && acc(dst) && acc(prefix, 1/8) && acc(lbl, 1/8)
	//@ invariant forall k int :: 0 <= k && k < len(ctxBytes) ==> acc(&ctxBytes[k], 1/8)
	//@ invariant dst[comp448PrefixLen+comp448LabelLen] == byte(cLen)
	//@ invariant forall k int :: 0 <= k && k < comp448PrefixLen ==> dst[k] == prefix[k]
	//@ invariant forall k int :: 0 <= k && k < comp448LabelLen ==> dst[comp448PrefixLen+k] == lbl[k]
	//@ invariant forall k int :: 0 <= k && k < m ==> dst[comp448MPrimeHeaderLen+k] == ctxBytes[k]
	for m := 0; m < cLen; {
		dst[comp448MPrimeHeaderLen+m] = ctxBytes[m]
		m++
	}
	return comp448MPrimeHeaderLen + cLen, true
}

/*@
requires acc(dst) && acc(digest, 1/8)
ensures  acc(dst) && acc(digest, 1/8)
ensures  ok == (comp448MPrimeHeaderLen <= ctxEnd && ctxEnd <= comp448MPrimeMaxLen - comp448PreHashSize)
ensures  ok ==> (totalLen == ctxEnd + comp448PreHashSize && comp448MPrimeMinLen <= totalLen && totalLen <= comp448MPrimeMaxLen)
ensures  ok ==> forall k int :: 0 <= k && k < ctxEnd ==> dst[k] == old(dst[k])
ensures  ok ==> forall k int :: 0 <= k && k < comp448PreHashSize ==> dst[ctxEnd+k] == digest[k]
ensures  !ok ==> totalLen == 0
@*/

func appendComposite448DigestCore(dst *[comp448MPrimeMaxLen]byte, ctxEnd int, digest *[comp448PreHashSize]byte) (totalLen int, ok bool) {
	if ctxEnd < comp448MPrimeHeaderLen || ctxEnd > comp448MPrimeMaxLen-comp448PreHashSize {
		return 0, false
	}
	//@ invariant 0 <= p && p <= comp448PreHashSize && acc(dst) && acc(digest, 1/8)
	//@ invariant forall k int :: 0 <= k && k < ctxEnd ==> dst[k] == old(dst[k])
	//@ invariant forall k int :: 0 <= k && k < p ==> dst[ctxEnd+k] == digest[k]
	for p := 0; p < comp448PreHashSize; {
		dst[ctxEnd+p] = digest[p]
		p++
	}
	return ctxEnd + comp448PreHashSize, true
}
