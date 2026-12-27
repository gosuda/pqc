package mldsa

import (
	"gosuda.org/pqc/internal/keccak"
	"gosuda.org/pqc/internal/kernels"
	"gosuda.org/pqc/internal/subtleext"
)

// Layer 1 Gobra-subset cleanroom FIPS 204 signing loop and rejection checks.

type signScratch struct {
	spec   paramSpec
	aHat   [maxK][maxL]poly
	s1Hat  [maxL]poly
	s2Hat  [maxK]poly
	t0Hat  [maxK]poly
	rhopp  [64]byte
	mu     [MuSize]byte
	c      poly
	w      [maxK]poly
	z      [maxL]poly
	ctilde [64]byte
}

/*@
requires acc(sc) && acc(sk, 1/2) && acc(mu, 1/2) && acc(rnd, 1/2)
requires (spec.k == 4 || spec.k == 6 || spec.k == 8) && (spec.l == 4 || spec.l == 5 || spec.l == 7)
requires forall j int, n int :: 0 <= j && j < spec.l && 0 <= n && n < 256 ==> -8380416 <= sk.s1[j][n] && sk.s1[j][n] <= 8380416
requires forall i int, n int :: 0 <= i && i < spec.k && 0 <= n && n < 256 ==> -8380416 <= sk.s2[i][n] && sk.s2[i][n] <= 8380416 && -8380416 <= sk.t0[i][n] && sk.t0[i][n] <= 8380416
ensures  acc(sc) && acc(sk, 1/2) && acc(mu, 1/2) && acc(rnd, 1/2) && sc.spec == spec
ensures  forall i int, j int, n int :: 0 <= i && i < spec.k && 0 <= j && j < spec.l && 0 <= n && n < 256 ==> 0 <= sc.aHat[i][j][n] && sc.aHat[i][j][n] < 8380417
ensures  forall j int, n int :: 0 <= j && j < spec.l && 0 <= n && n < 256 ==> -75423753 <= sc.s1Hat[j][n] && sc.s1Hat[j][n] <= 75423753
ensures  forall i int, n int :: 0 <= i && i < spec.k && 0 <= n && n < 256 ==> -75423753 <= sc.s2Hat[i][n] && sc.s2Hat[i][n] <= 75423753 && -75423753 <= sc.t0Hat[i][n] && sc.t0Hat[i][n] <= 75423753
@*/

func (sc *signScratch) init(spec paramSpec, sk *expandedSK, mu *[MuSize]byte, rnd *[32]byte) {
	k, l := spec.k, spec.l
	if k > maxK || l > maxL {
		return
	}
	sc.spec = spec
	sc.mu = *mu
	//@ invariant 0 <= i && i <= k && acc(sc) && acc(sk, 1/2) && sc.spec == spec
	//@ invariant forall j int, n int :: 0 <= j && j < l && 0 <= n && n < 256 ==> -8380416 <= sk.s1[j][n] && sk.s1[j][n] <= 8380416
	//@ invariant forall r int, n int :: 0 <= r && r < k && 0 <= n && n < 256 ==> -8380416 <= sk.s2[r][n] && sk.s2[r][n] <= 8380416 && -8380416 <= sk.t0[r][n] && sk.t0[r][n] <= 8380416
	//@ invariant forall r int, j int, n int :: 0 <= r && r < i && 0 <= j && j < l && 0 <= n && n < 256 ==> 0 <= sc.aHat[r][j][n] && sc.aHat[r][j][n] < 8380417
	for i := 0; i < k; {
		expandARow(&sk.rho, uint8(i), l, &sc.aHat[i])
		i++
	}
	//@ invariant 0 <= j && j <= l && acc(sc) && acc(sk, 1/2) && sc.spec == spec
	//@ invariant forall c int, n int :: 0 <= c && c < l && 0 <= n && n < 256 ==> -8380416 <= sk.s1[c][n] && sk.s1[c][n] <= 8380416
	//@ invariant forall r int, n int :: 0 <= r && r < k && 0 <= n && n < 256 ==> -8380416 <= sk.s2[r][n] && sk.s2[r][n] <= 8380416 && -8380416 <= sk.t0[r][n] && sk.t0[r][n] <= 8380416
	//@ invariant forall r int, c int, n int :: 0 <= r && r < k && 0 <= c && c < l && 0 <= n && n < 256 ==> 0 <= sc.aHat[r][c][n] && sc.aHat[r][c][n] < 8380417
	//@ invariant forall r int, n int :: 0 <= r && r < j && 0 <= n && n < 256 ==> -75423753 <= sc.s1Hat[r][n] && sc.s1Hat[r][n] <= 75423753
	for j := 0; j < l; {
		sc.s1Hat[j] = sk.s1[j]
		kernels.MLDSANTT((*[256]int32)(&sc.s1Hat[j]))
		j++
	}
	//@ invariant 0 <= i && i <= k && acc(sc) && acc(sk, 1/2) && sc.spec == spec
	//@ invariant forall r int, n int :: 0 <= r && r < k && 0 <= n && n < 256 ==> -8380416 <= sk.s2[r][n] && sk.s2[r][n] <= 8380416 && -8380416 <= sk.t0[r][n] && sk.t0[r][n] <= 8380416
	//@ invariant forall r int, c int, n int :: 0 <= r && r < k && 0 <= c && c < l && 0 <= n && n < 256 ==> 0 <= sc.aHat[r][c][n] && sc.aHat[r][c][n] < 8380417
	//@ invariant forall c int, n int :: 0 <= c && c < l && 0 <= n && n < 256 ==> -75423753 <= sc.s1Hat[c][n] && sc.s1Hat[c][n] <= 75423753
	//@ invariant forall r int, n int :: 0 <= r && r < i && 0 <= n && n < 256 ==> -75423753 <= sc.s2Hat[r][n] && sc.s2Hat[r][n] <= 75423753 && -75423753 <= sc.t0Hat[r][n] && sc.t0Hat[r][n] <= 75423753
	for i := 0; i < k; {
		sc.s2Hat[i] = sk.s2[i]
		kernels.MLDSANTT((*[256]int32)(&sc.s2Hat[i]))
		sc.t0Hat[i] = sk.t0[i]
		kernels.MLDSANTT((*[256]int32)(&sc.t0Hat[i]))
		i++
	}
	var rIn /*@ @ @*/ [128]byte
	copy(rIn[0:32], sk.key[:] /*@, perm(1/2) @*/)
	copy(rIn[32:64], rnd[:] /*@, perm(1/2) @*/)
	copy(rIn[64:128], mu[:] /*@, perm(1/2) @*/)
	keccak.SumSHAKE256(sc.rhopp[:], rIn[:])
	subtleext.ClearBytes(rIn[:])
}

/*@
requires acc(sk, 1/2) && acc(mu, 1/2) && acc(rnd, 1/2) && validSigSpec(spec)
requires (spec.k == 4 || spec.k == 6 || spec.k == 8) && (spec.l == 4 || spec.l == 5 || spec.l == 7)
requires (spec.gamma1 == 131072 && spec.polyZBytes == 576) || (spec.gamma1 == 524288 && spec.polyZBytes == 640)
requires (spec.gamma2 == 95232 && spec.polyW1Bytes == 192) || (spec.gamma2 == 261888 && spec.polyW1Bytes == 128)
requires 0 <= spec.beta && spec.beta < spec.gamma2 && spec.gamma2 < spec.gamma1 && 0 <= spec.tau && spec.tau <= 256
requires spec.sigSize == spec.ctildeBytes+spec.l*spec.polyZBytes+spec.omega+spec.k && len(sigOut) == spec.sigSize
requires forall j int, n int :: 0 <= j && j < spec.l && 0 <= n && n < 256 ==> -8380416 <= sk.s1[j][n] && sk.s1[j][n] <= 8380416
requires forall i int, n int :: 0 <= i && i < spec.k && 0 <= n && n < 256 ==> -8380416 <= sk.s2[i][n] && sk.s2[i][n] <= 8380416 && -8380416 <= sk.t0[i][n] && sk.t0[i][n] <= 8380416
requires forall i int :: 0 <= i && i < len(sigOut) ==> acc(&sigOut[i])
ensures  acc(sk, 1/2) && acc(mu, 1/2) && acc(rnd, 1/2)
ensures  forall i int :: 0 <= i && i < len(sigOut) ==> acc(&sigOut[i])
@*/

func (sk *expandedSK) signMu(spec paramSpec, mu *[MuSize]byte, rnd *[32]byte, sigOut []byte) {
	var sc /*@ @ @*/ signScratch
	sc.init(spec, sk, mu, rnd)

	var kappa uint16
	//@ invariant acc(&sc) && sc.spec == spec
	//@ invariant forall i int, j int, n int :: 0 <= i && i < spec.k && 0 <= j && j < spec.l && 0 <= n && n < 256 ==> -75423753 <= sc.aHat[i][j][n] && sc.aHat[i][j][n] <= 75423753
	//@ invariant forall j int, n int :: 0 <= j && j < spec.l && 0 <= n && n < 256 ==> -75423753 <= sc.s1Hat[j][n] && sc.s1Hat[j][n] <= 75423753
	//@ invariant forall i int, n int :: 0 <= i && i < spec.k && 0 <= n && n < 256 ==> -75423753 <= sc.s2Hat[i][n] && sc.s2Hat[i][n] <= 75423753 && -75423753 <= sc.t0Hat[i][n] && sc.t0Hat[i][n] <= 75423753
	//@ invariant forall idx int :: 0 <= idx && idx < len(sigOut) ==> acc(&sigOut[idx])
	for {
		if sc.tryAttempt(kappa, sigOut) {
			clearSignScratch(&sc)
			return
		}
		kappa += uint16(spec.l) //nolint:gosec // l in {4,5,7}
	}
}

/*@
requires acc(&sc.spec, 1/2) && acc(&sc.aHat, 1/2) && acc(&sc.w) && acc(yHat, 1/2) && acc(w1Packed) && validSigSpec(sc.spec)
requires (sc.spec.gamma2 == 95232 && sc.spec.polyW1Bytes == 192) || (sc.spec.gamma2 == 261888 && sc.spec.polyW1Bytes == 128)
requires forall i int, j int, n int :: 0 <= i && i < sc.spec.k && 0 <= j && j < sc.spec.l && 0 <= n && n < 256 ==> -75423753 <= sc.aHat[i][j][n] && sc.aHat[i][j][n] <= 75423753
requires forall j int, n int :: 0 <= j && j < sc.spec.l && 0 <= n && n < 256 ==> -75423753 <= yHat[j][n] && yHat[j][n] <= 75423753
ensures  acc(&sc.spec, 1/2) && acc(&sc.aHat, 1/2) && acc(&sc.w) && acc(yHat, 1/2) && acc(w1Packed)
ensures  validSigSpec(sc.spec)
ensures  forall i int, j int, n int :: 0 <= i && i < sc.spec.k && 0 <= j && j < sc.spec.l && 0 <= n && n < 256 ==> -75423753 <= sc.aHat[i][j][n] && sc.aHat[i][j][n] <= 75423753
ensures  forall i int, n int :: 0 <= i && i < sc.spec.k && 0 <= n && n < 256 ==> -8380416 <= sc.w[i][n] && sc.w[i][n] <= 8380416
@*/

func (sc *signScratch) computeWAndPack(yHat *[maxL]poly, w1Packed *[maxK * 192]byte) {
	spec := sc.spec
	k, l := spec.k, spec.l
	if k > maxK || l > maxL {
		return
	}
	var w1 /*@ @ @*/ [256]uint32
	//@ invariant 0 <= i && i <= k && acc(&sc.spec, 1/2) && acc(&sc.aHat, 1/2) && acc(&sc.w) && acc(yHat, 1/2) && acc(w1Packed) && acc(&w1)
	//@ invariant sc.spec == spec
	//@ invariant forall r int, c int, n int :: 0 <= r && r < k && 0 <= c && c < l && 0 <= n && n < 256 ==> -75423753 <= sc.aHat[r][c][n] && sc.aHat[r][c][n] <= 75423753
	//@ invariant forall c int, n int :: 0 <= c && c < l && 0 <= n && n < 256 ==> -75423753 <= yHat[c][n] && yHat[c][n] <= 75423753
	//@ invariant forall r int, n int :: 0 <= r && r < i && 0 <= n && n < 256 ==> -8380416 <= sc.w[r][n] && sc.w[r][n] <= 8380416
	for i := 0; i < k; {
		sc.w[i] = poly{}
		//@ invariant 0 <= j && j <= l && acc(&sc.spec, 1/2) && acc(&sc.aHat, 1/2) && acc(&sc.w) && acc(yHat, 1/2) && acc(w1Packed) && acc(&w1)
		//@ invariant sc.spec == spec
		//@ invariant forall r int, c int, n int :: 0 <= r && r < k && 0 <= c && c < l && 0 <= n && n < 256 ==> -75423753 <= sc.aHat[r][c][n] && sc.aHat[r][c][n] <= 75423753
		//@ invariant forall c int, n int :: 0 <= c && c < l && 0 <= n && n < 256 ==> -75423753 <= yHat[c][n] && yHat[c][n] <= 75423753
		//@ invariant forall r int, n int :: 0 <= r && r < i && 0 <= n && n < 256 ==> -8380416 <= sc.w[r][n] && sc.w[r][n] <= 8380416
		//@ invariant forall n int :: 0 <= n && n < 256 ==> -8380417*int32(j) <= sc.w[i][n] && sc.w[i][n] <= 8380417*int32(j)
		for j := 0; j < l; {
			kernels.MLDSAPointwiseMontAccum((*[256]int32)(&sc.w[i]), (*[256]int32)(&sc.aHat[i][j]), (*[256]int32)(&yHat[j]))
			j++
		}
		polyReduce32(&sc.w[i])
		kernels.MLDSAINTT((*[256]int32)(&sc.w[i]))
		//@ invariant 0 <= n && n <= 256 && acc(&sc.spec, 1/2) && acc(&sc.aHat, 1/2) && acc(&sc.w) && acc(yHat, 1/2) && acc(w1Packed) && acc(&w1)
		//@ invariant sc.spec == spec
		//@ invariant forall r int, c int, m int :: 0 <= r && r < k && 0 <= c && c < l && 0 <= m && m < 256 ==> -75423753 <= sc.aHat[r][c][m] && sc.aHat[r][c][m] <= 75423753
		//@ invariant forall c int, m int :: 0 <= c && c < l && 0 <= m && m < 256 ==> -75423753 <= yHat[c][m] && yHat[c][m] <= 75423753
		//@ invariant forall r int, m int :: 0 <= r && r <= i && 0 <= m && m < 256 ==> -8380416 <= sc.w[r][m] && sc.w[r][m] <= 8380416
		for n := 0; n < 256; {
			w1[n], _ = decomposeCoeff(kernels.MLDSAFreeze(sc.w[i][n]), spec.gamma2)
			n++
		}
		packW1(sliceRange(w1Packed[:], i*spec.polyW1Bytes, (i+1)*spec.polyW1Bytes), &w1, spec.gamma2)
		i++
	}
	clearW1(&w1)
}

/*@
requires acc(&sc.spec, 1/2) && acc(&sc.c, 1/2) && acc(&sc.s1Hat, 1/2) && acc(&sc.z) && acc(y, 1/2)
requires validSigSpec(sc.spec) && 0 <= sc.spec.beta && sc.spec.beta < sc.spec.gamma1 && sc.spec.gamma1 < 8380417
requires forall n int :: 0 <= n && n < 256 ==> -75423753 <= sc.c[n] && sc.c[n] <= 75423753
requires forall j int, n int :: 0 <= j && j < sc.spec.l && 0 <= n && n < 256 ==> -75423753 <= sc.s1Hat[j][n] && sc.s1Hat[j][n] <= 75423753
requires forall j int, n int :: 0 <= j && j < sc.spec.l && 0 <= n && n < 256 ==> -8380416 <= y[j][n] && y[j][n] <= 8380416
ensures  acc(&sc.spec, 1/2) && acc(&sc.c, 1/2) && acc(&sc.s1Hat, 1/2) && acc(&sc.z) && acc(y, 1/2)
ensures  validSigSpec(sc.spec)
ensures  forall n int :: 0 <= n && n < 256 ==> -75423753 <= sc.c[n] && sc.c[n] <= 75423753
ensures  forall j int, n int :: 0 <= j && j < sc.spec.l && 0 <= n && n < 256 ==> -75423753 <= sc.s1Hat[j][n] && sc.s1Hat[j][n] <= 75423753
@*/

func (sc *signScratch) computeZBadMask(y *[maxL]poly) uint32 {
	spec := sc.spec
	l := spec.l
	if l > maxL {
		return 1
	}
	var zBadMask uint32
	var cs1 /*@ @ @*/ poly
	//@ invariant 0 <= j && j <= l && acc(&sc.spec, 1/2) && acc(&sc.c, 1/2) && acc(&sc.s1Hat, 1/2) && acc(&sc.z) && acc(y, 1/2) && acc(&cs1)
	//@ invariant sc.spec == spec
	//@ invariant forall n int :: 0 <= n && n < 256 ==> -75423753 <= sc.c[n] && sc.c[n] <= 75423753
	//@ invariant forall c int, n int :: 0 <= c && c < l && 0 <= n && n < 256 ==> -75423753 <= sc.s1Hat[c][n] && sc.s1Hat[c][n] <= 75423753 && -8380416 <= y[c][n] && y[c][n] <= 8380416
	for j := 0; j < l; {
		cs1 = poly{}
		kernels.MLDSAPointwiseMontAccum((*[256]int32)(&cs1), (*[256]int32)(&sc.c), (*[256]int32)(&sc.s1Hat[j]))
		polyReduce32(&cs1)
		kernels.MLDSAINTT((*[256]int32)(&cs1))
		//@ invariant 0 <= n && n <= 256 && acc(&sc.spec, 1/2) && acc(&sc.c, 1/2) && acc(&sc.s1Hat, 1/2) && acc(&sc.z) && acc(y, 1/2) && acc(&cs1)
		//@ invariant sc.spec == spec
		//@ invariant forall m int :: 0 <= m && m < 256 ==> -75423753 <= sc.c[m] && sc.c[m] <= 75423753 && -8380417 < cs1[m] && cs1[m] < 8380417
		//@ invariant forall c int, m int :: 0 <= c && c < l && 0 <= m && m < 256 ==> -75423753 <= sc.s1Hat[c][m] && sc.s1Hat[c][m] <= 75423753 && -8380416 <= y[c][m] && y[c][m] <= 8380416
		for n := 0; n < 256; {
			sc.z[j][n] = kernels.MLDSAReduce32(y[j][n] + cs1[n])
			n++
		}
		zBadMask |= polyCheckNormMask(&sc.z[j], spec.gamma1-spec.beta)
		j++
	}
	clearPoly(&cs1)
	return zBadMask
}

/*@
requires acc(&sc.spec, 1/2) && acc(&sc.aHat, 1/2) && acc(&sc.s1Hat, 1/2) && acc(&sc.s2Hat, 1/2) && acc(&sc.t0Hat, 1/2) && acc(&sc.rhopp, 1/2) && acc(&sc.mu, 1/2)
requires acc(&sc.c) && acc(&sc.w) && acc(&sc.z) && acc(&sc.ctilde) && validSigSpec(sc.spec)
requires (sc.spec.k == 4 || sc.spec.k == 6 || sc.spec.k == 8) && (sc.spec.l == 4 || sc.spec.l == 5 || sc.spec.l == 7)
requires (sc.spec.gamma1 == 131072 && sc.spec.polyZBytes == 576) || (sc.spec.gamma1 == 524288 && sc.spec.polyZBytes == 640)
requires (sc.spec.gamma2 == 95232 && sc.spec.polyW1Bytes == 192) || (sc.spec.gamma2 == 261888 && sc.spec.polyW1Bytes == 128)
requires 0 <= sc.spec.beta && sc.spec.beta < sc.spec.gamma2 && sc.spec.gamma2 < sc.spec.gamma1 && 0 <= sc.spec.tau && sc.spec.tau <= 256
requires sc.spec.sigSize == sc.spec.ctildeBytes+sc.spec.l*sc.spec.polyZBytes+sc.spec.omega+sc.spec.k && len(sigOut) == sc.spec.sigSize
requires forall i int, j int, n int :: 0 <= i && i < sc.spec.k && 0 <= j && j < sc.spec.l && 0 <= n && n < 256 ==> -75423753 <= sc.aHat[i][j][n] && sc.aHat[i][j][n] <= 75423753
requires forall j int, n int :: 0 <= j && j < sc.spec.l && 0 <= n && n < 256 ==> -75423753 <= sc.s1Hat[j][n] && sc.s1Hat[j][n] <= 75423753
requires forall i int, n int :: 0 <= i && i < sc.spec.k && 0 <= n && n < 256 ==> -75423753 <= sc.s2Hat[i][n] && sc.s2Hat[i][n] <= 75423753 && -75423753 <= sc.t0Hat[i][n] && sc.t0Hat[i][n] <= 75423753
requires forall i int :: 0 <= i && i < len(sigOut) ==> acc(&sigOut[i])
ensures  acc(&sc.spec, 1/2) && acc(&sc.aHat, 1/2) && acc(&sc.s1Hat, 1/2) && acc(&sc.s2Hat, 1/2) && acc(&sc.t0Hat, 1/2) && acc(&sc.rhopp, 1/2) && acc(&sc.mu, 1/2)
ensures  acc(&sc.c) && acc(&sc.w) && acc(&sc.z) && acc(&sc.ctilde) && validSigSpec(sc.spec)
ensures  forall i int, j int, n int :: 0 <= i && i < sc.spec.k && 0 <= j && j < sc.spec.l && 0 <= n && n < 256 ==> -75423753 <= sc.aHat[i][j][n] && sc.aHat[i][j][n] <= 75423753
ensures  forall j int, n int :: 0 <= j && j < sc.spec.l && 0 <= n && n < 256 ==> -75423753 <= sc.s1Hat[j][n] && sc.s1Hat[j][n] <= 75423753
ensures  forall i int, n int :: 0 <= i && i < sc.spec.k && 0 <= n && n < 256 ==> -75423753 <= sc.s2Hat[i][n] && sc.s2Hat[i][n] <= 75423753 && -75423753 <= sc.t0Hat[i][n] && sc.t0Hat[i][n] <= 75423753
ensures  forall i int :: 0 <= i && i < len(sigOut) ==> acc(&sigOut[i])
@*/

func (sc *signScratch) tryAttempt(kappa uint16, sigOut []byte) bool {
	spec := sc.spec
	l := spec.l
	if !validSigSpec(spec) || l > maxL {
		return false
	}
	var y /*@ @ @*/ [maxL]poly
	var yHat /*@ @ @*/ [maxL]poly
	expandMaskVec(&sc.rhopp, kappa, spec, &y)
	//@ invariant 0 <= j && j <= l && acc(&y) && acc(&yHat)
	//@ invariant forall c int, n int :: 0 <= c && c < l && 0 <= n && n < 256 ==> -spec.gamma1 < y[c][n] && y[c][n] <= spec.gamma1
	//@ invariant forall r int, n int :: 0 <= r && r < j && 0 <= n && n < 256 ==> -75423753 <= yHat[r][n] && yHat[r][n] <= 75423753
	for j := 0; j < l; {
		yHat[j] = y[j]
		kernels.MLDSANTT((*[256]int32)(&yHat[j]))
		j++
	}
	var w1Packed /*@ @ @*/ [maxK * 192]byte
	sc.computeWAndPack(&yHat, &w1Packed)
	clearPolyL(&yHat)

	xof /*@ @ @*/ := keccak.NewSHAKE256()
	xof.Write(sc.mu[:])
	xof.Write(sliceRange(w1Packed[:], 0, spec.k*spec.polyW1Bytes))
	xof.Read(sliceRange(sc.ctilde[:], 0, spec.ctildeBytes))
	xof.Zeroize()
	subtleext.ClearBytes(w1Packed[:])

	sc.c = sampleInBall(sliceRange(sc.ctilde[:], 0, spec.ctildeBytes), spec.tau)
	kernels.MLDSANTT((*[256]int32)(&sc.c))

	zBadMask := sc.computeZBadMask(&y)
	clearPolyL(&y)
	if subtleext.DeclassifyBool(zBadMask != 0, "mldsa_reject_check") {
		return false
	}
	return sc.finishAttempt(sigOut)
}

/*@
requires acc(sc, 1/2) && validSigSpec(sc.spec)
requires (sc.spec.k == 4 || sc.spec.k == 6 || sc.spec.k == 8) && (sc.spec.l == 4 || sc.spec.l == 5 || sc.spec.l == 7)
requires (sc.spec.gamma1 == 131072 && sc.spec.polyZBytes == 576) || (sc.spec.gamma1 == 524288 && sc.spec.polyZBytes == 640)
requires (sc.spec.gamma2 == 95232 || sc.spec.gamma2 == 261888) && 0 <= sc.spec.beta && sc.spec.beta < sc.spec.gamma2
requires sc.spec.sigSize == sc.spec.ctildeBytes+sc.spec.l*sc.spec.polyZBytes+sc.spec.omega+sc.spec.k && len(sigOut) == sc.spec.sigSize
requires forall n int :: 0 <= n && n < 256 ==> -75423753 <= sc.c[n] && sc.c[n] <= 75423753
requires forall i int, n int :: 0 <= i && i < sc.spec.k && 0 <= n && n < 256 ==> -8380416 <= sc.w[i][n] && sc.w[i][n] <= 8380416 && -75423753 <= sc.s2Hat[i][n] && sc.s2Hat[i][n] <= 75423753 && -75423753 <= sc.t0Hat[i][n] && sc.t0Hat[i][n] <= 75423753
requires forall i int :: 0 <= i && i < len(sigOut) ==> acc(&sigOut[i])
ensures  acc(sc, 1/2)
ensures  forall i int :: 0 <= i && i < len(sigOut) ==> acc(&sigOut[i])
@*/

func (sc *signScratch) finishAttempt(sigOut []byte) bool {
	if !validSigSpec(sc.spec) {
		return false
	}
	var rMinusCS2 /*@ @ @*/ [maxK]poly
	if subtleext.DeclassifyBool(sc.computeR0BadMask(&rMinusCS2) != 0, "mldsa_reject_check") {
		clearPolyK(&rMinusCS2)
		return false
	}
	var hints /*@ @ @*/ [maxK][256]uint8
	if subtleext.DeclassifyBool(sc.computeHintsBadMask(&rMinusCS2, &hints) != 0, "mldsa_reject_check") {
		clearPolyK(&rMinusCS2)
		clearHints(&hints)
		return false
	}
	clearPolyK(&rMinusCS2)
	sc.encodeSignature(sigOut, &hints)
	clearHints(&hints)
	return true
}

/*@
requires acc(sc, 1/2) && acc(hints, 1/2) && validSigSpec(sc.spec)
requires (sc.spec.gamma1 == 131072 && sc.spec.polyZBytes == 576) || (sc.spec.gamma1 == 524288 && sc.spec.polyZBytes == 640)
requires len(sigOut) == sc.spec.ctildeBytes+sc.spec.l*sc.spec.polyZBytes+sc.spec.omega+sc.spec.k
requires forall i int :: 0 <= i && i < len(sigOut) ==> acc(&sigOut[i])
ensures  acc(sc, 1/2) && acc(hints, 1/2)
ensures  forall i int :: 0 <= i && i < len(sigOut) ==> acc(&sigOut[i])
@*/

func (sc *signScratch) encodeSignature(sigOut []byte, hints *[maxK][256]uint8) {
	spec := sc.spec
	l := spec.l
	if !validSigSpec(spec) || l > maxL {
		return
	}
	copy(sliceRange(sigOut, 0, spec.ctildeBytes), sliceRange(sc.ctilde[:], 0, spec.ctildeBytes) /*@, perm(1/2) @*/)
	//@ invariant 0 <= j && j <= l && acc(sc, 1/2)
	//@ invariant forall idx int :: 0 <= idx && idx < len(sigOut) ==> acc(&sigOut[idx])
	for j := 0; j < l; {
		off := spec.ctildeBytes + j*spec.polyZBytes
		packZ(sliceRange(sigOut, off, off+spec.polyZBytes), &sc.z[j], spec.gamma1)
		j++
	}
	hintOff := spec.ctildeBytes + l*spec.polyZBytes
	packHints(sliceRange(sigOut, hintOff, hintOff+spec.omega+spec.k), hints, spec.k, spec.omega)
}

/*@
requires acc(sc, 1/2) && acc(rMinusCS2) && validSigSpec(sc.spec)
requires (sc.spec.gamma2 == 95232 || sc.spec.gamma2 == 261888) && 0 <= sc.spec.beta && sc.spec.beta < sc.spec.gamma2
requires forall n int :: 0 <= n && n < 256 ==> -75423753 <= sc.c[n] && sc.c[n] <= 75423753
requires forall i int, n int :: 0 <= i && i < sc.spec.k && 0 <= n && n < 256 ==> -8380416 <= sc.w[i][n] && sc.w[i][n] <= 8380416 && -75423753 <= sc.s2Hat[i][n] && sc.s2Hat[i][n] <= 75423753
ensures  acc(sc, 1/2) && acc(rMinusCS2) && validSigSpec(sc.spec) && sc.spec == old(sc.spec)
ensures  forall i int, n int :: 0 <= i && i < sc.spec.k && 0 <= n && n < 256 ==> -6283009 <= rMinusCS2[i][n] && rMinusCS2[i][n] <= 6283008
@*/

func (sc *signScratch) computeR0BadMask(rMinusCS2 *[maxK]poly) uint32 {
	spec := sc.spec
	k := spec.k
	if k > maxK {
		return 1
	}
	var badMask uint32
	var cs2 /*@ @ @*/ poly
	var r0Poly /*@ @ @*/ poly
	//@ invariant 0 <= i && i <= k && acc(sc, 1/2) && acc(rMinusCS2) && acc(&cs2) && acc(&r0Poly)
	//@ invariant sc.spec == spec && forall m int :: 0 <= m && m < 256 ==> -75423753 <= sc.c[m] && sc.c[m] <= 75423753
	//@ invariant forall r int, m int :: 0 <= r && r < k && 0 <= m && m < 256 ==> -8380416 <= sc.w[r][m] && sc.w[r][m] <= 8380416 && -75423753 <= sc.s2Hat[r][m] && sc.s2Hat[r][m] <= 75423753
	//@ invariant forall r int, n int :: 0 <= r && r < i && 0 <= n && n < 256 ==> -6283009 <= rMinusCS2[r][n] && rMinusCS2[r][n] <= 6283008
	for i := 0; i < k; {
		cs2 = poly{}
		kernels.MLDSAPointwiseMontAccum((*[256]int32)(&cs2), (*[256]int32)(&sc.c), (*[256]int32)(&sc.s2Hat[i]))
		polyReduce32(&cs2)
		kernels.MLDSAINTT((*[256]int32)(&cs2))
		//@ invariant 0 <= n && n <= 256 && acc(sc, 1/2) && acc(rMinusCS2) && acc(&cs2) && acc(&r0Poly)
		//@ invariant sc.spec == spec && forall m int :: 0 <= m && m < 256 ==> -75423753 <= sc.c[m] && sc.c[m] <= 75423753 && -8380417 < cs2[m] && cs2[m] < 8380417
		//@ invariant forall r int, m int :: 0 <= r && r < k && 0 <= m && m < 256 ==> -8380416 <= sc.w[r][m] && sc.w[r][m] <= 8380416 && -75423753 <= sc.s2Hat[r][m] && sc.s2Hat[r][m] <= 75423753
		//@ invariant forall r int, m int :: 0 <= r && r < i && 0 <= m && m < 256 ==> -6283009 <= rMinusCS2[r][m] && rMinusCS2[r][m] <= 6283008
		//@ invariant forall m int :: 0 <= m && m < n ==> -6283009 <= rMinusCS2[i][m] && rMinusCS2[i][m] <= 6283008
		for n := 0; n < 256; {
			v := kernels.MLDSAReduce32(sc.w[i][n] - cs2[n])
			rMinusCS2[i][n] = v
			_, r0Poly[n] = decomposeCoeff(kernels.MLDSAFreeze(v), spec.gamma2)
			n++
		}
		badMask |= polyCheckNormMask(&r0Poly, spec.gamma2-spec.beta)
		i++
	}
	clearPoly(&cs2)
	clearPoly(&r0Poly)
	return badMask
}

/*@
requires acc(sc, 1/2) && acc(rMinusCS2, 1/2) && acc(hints) && validSigSpec(sc.spec)
requires sc.spec.gamma2 == 95232 || sc.spec.gamma2 == 261888
requires forall n int :: 0 <= n && n < 256 ==> -75423753 <= sc.c[n] && sc.c[n] <= 75423753
requires forall i int, n int :: 0 <= i && i < sc.spec.k && 0 <= n && n < 256 ==> -75423753 <= sc.t0Hat[i][n] && sc.t0Hat[i][n] <= 75423753 && -6283009 <= rMinusCS2[i][n] && rMinusCS2[i][n] <= 6283008
ensures  acc(sc, 1/2) && acc(rMinusCS2, 1/2) && acc(hints) && validSigSpec(sc.spec) && sc.spec == old(sc.spec)
ensures  forall i int, n int :: 0 <= i && i < sc.spec.k && 0 <= n && n < 256 ==> 0 <= hints[i][n] && hints[i][n] <= 1
@*/

func (sc *signScratch) computeHintsBadMask(rMinusCS2 *[maxK]poly, hints *[maxK][256]uint8) uint32 {
	spec := sc.spec
	k := spec.k
	if k > maxK {
		return 1
	}
	var ct0BadMask uint32
	var ct0 /*@ @ @*/ poly
	var negCT0 /*@ @ @*/ poly
	var wPrime /*@ @ @*/ poly
	hintCount := 0
	//@ invariant 0 <= i && i <= k && acc(sc, 1/2) && acc(rMinusCS2, 1/2) && acc(hints) && acc(&ct0) && acc(&negCT0) && acc(&wPrime)
	//@ invariant sc.spec == spec && forall m int :: 0 <= m && m < 256 ==> -75423753 <= sc.c[m] && sc.c[m] <= 75423753
	//@ invariant forall r int, m int :: 0 <= r && r < k && 0 <= m && m < 256 ==> -75423753 <= sc.t0Hat[r][m] && sc.t0Hat[r][m] <= 75423753 && -6283009 <= rMinusCS2[r][m] && rMinusCS2[r][m] <= 6283008
	//@ invariant forall r int, n int :: 0 <= r && r < i && 0 <= n && n < 256 ==> 0 <= hints[r][n] && hints[r][n] <= 1
	for i := 0; i < k; {
		ct0 = poly{}
		kernels.MLDSAPointwiseMontAccum((*[256]int32)(&ct0), (*[256]int32)(&sc.c), (*[256]int32)(&sc.t0Hat[i]))
		polyReduce32(&ct0)
		kernels.MLDSAINTT((*[256]int32)(&ct0))
		//@ invariant 0 <= n && n <= 256 && acc(sc, 1/2) && acc(rMinusCS2, 1/2) && acc(hints) && acc(&ct0) && acc(&negCT0) && acc(&wPrime)
		//@ invariant sc.spec == spec && forall m int :: 0 <= m && m < 256 ==> -75423753 <= sc.c[m] && sc.c[m] <= 75423753 && -8380417 < ct0[m] && ct0[m] < 8380417
		//@ invariant forall r int, m int :: 0 <= r && r < k && 0 <= m && m < 256 ==> -75423753 <= sc.t0Hat[r][m] && sc.t0Hat[r][m] <= 75423753 && -6283009 <= rMinusCS2[r][m] && rMinusCS2[r][m] <= 6283008
		//@ invariant forall r int, m int :: 0 <= r && r < i && 0 <= m && m < 256 ==> 0 <= hints[r][m] && hints[r][m] <= 1
		//@ invariant forall m int :: 0 <= m && m < n ==> wPrime[m] <= 12566017 && wPrime[m]+negCT0[m] <= 18849026
		for n := 0; n < 256; {
			v := kernels.MLDSAReduce32(ct0[n])
			ct0[n] = v
			negCT0[n] = -v
			wPrime[n] = rMinusCS2[i][n] + v
			n++
		}
		ct0BadMask |= polyCheckNormMask(&ct0, spec.gamma2)
		hintCount += makePolyHints(&hints[i], &negCT0, &wPrime, spec.gamma2)
		i++
	}
	clearPoly(&ct0)
	clearPoly(&negCT0)
	clearPoly(&wPrime)
	// Sign bit of (spec.omega - hintCount) is 1 iff hintCount > spec.omega.
	hintBadMask := uint32((int32(spec.omega) - int32(hintCount)) >> 31) //nolint:gosec // hintCount <= 256*8
	return ct0BadMask | hintBadMask
}
