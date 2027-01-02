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
requires acc(aHat) && acc(rho, 1/4)
requires (k == 4 || k == 6 || k == 8) && (l == 4 || l == 5 || l == 7)
ensures  acc(aHat) && acc(rho, 1/4)
ensures  forall i int, j int, n int :: 0 <= i && i < k && 0 <= j && j < l && 0 <= n && n < 256 ==> 0 <= aHat[i][j][n] && aHat[i][j][n] < 8380417
@*/

func initMatrixA(aHat *[maxK][maxL]poly, rho *[32]byte, k, l int) {
	if k > maxK || l > maxL {
		return
	}
	//@ invariant 0 <= i && i <= k && acc(aHat) && acc(rho, 1/4)
	//@ invariant forall r int, j int, n int :: 0 <= r && r < i && 0 <= j && j < l && 0 <= n && n < 256 ==> 0 <= aHat[r][j][n] && aHat[r][j][n] < 8380417
	for i := 0; i < k; {
		expandARow(rho, uint8(i), l, &aHat[i])
		i++
	}
}

/*@
requires acc(dst) && acc(src, 1/4) && (l == 4 || l == 5 || l == 7)
requires forall j int, n int :: 0 <= j && j < maxL && 0 <= n && n < 256 ==> -2147483648 <= src[j][n] && src[j][n] <= 2147483647
ensures  acc(dst) && acc(src, 1/4)
ensures  forall j int, n int :: 0 <= j && j < l && 0 <= n && n < 256 ==> -75423753 <= dst[j][n] && dst[j][n] <= 75423753
@*/

func initNTTVecL(dst, src *[maxL]poly, l int) {
	if l > maxL {
		return
	}
	//@ invariant 0 <= j && j <= l && acc(dst) && acc(src, 1/4)
	//@ invariant forall c int, n int :: 0 <= c && c < maxL && 0 <= n && n < 256 ==> -2147483648 <= src[c][n] && src[c][n] <= 2147483647
	//@ invariant forall r int, n int :: 0 <= r && r < j && 0 <= n && n < 256 ==> -75423753 <= dst[r][n] && dst[r][n] <= 75423753
	for j := 0; j < l; {
		copyReducePoly(&dst[j], &src[j])
		kernels.MLDSANTT((*[256]int32)(&dst[j]))
		j++
	}
}

/*@
requires acc(dst) && acc(src, 1/4) && (k == 4 || k == 6 || k == 8)
requires forall i int, n int :: 0 <= i && i < maxK && 0 <= n && n < 256 ==> -2147483648 <= src[i][n] && src[i][n] <= 2147483647
ensures  acc(dst) && acc(src, 1/4)
ensures  forall i int, n int :: 0 <= i && i < k && 0 <= n && n < 256 ==> -75423753 <= dst[i][n] && dst[i][n] <= 75423753
@*/

func initNTTVecK(dst, src *[maxK]poly, k int) {
	if k > maxK {
		return
	}
	//@ invariant 0 <= i && i <= k && acc(dst) && acc(src, 1/4)
	//@ invariant forall r int, n int :: 0 <= r && r < maxK && 0 <= n && n < 256 ==> -2147483648 <= src[r][n] && src[r][n] <= 2147483647
	//@ invariant forall r int, n int :: 0 <= r && r < i && 0 <= n && n < 256 ==> -75423753 <= dst[r][n] && dst[r][n] <= 75423753
	for i := 0; i < k; {
		copyReducePoly(&dst[i], &src[i])
		kernels.MLDSANTT((*[256]int32)(&dst[i]))
		i++
	}
}

/*@
requires acc(sc) && acc(sk, 1/2) && acc(mu, 1/2) && acc(rnd, 1/2)
requires (spec.k == 4 || spec.k == 6 || spec.k == 8) && (spec.l == 4 || spec.l == 5 || spec.l == 7)
requires forall j int, n int :: 0 <= j && j < maxL && 0 <= n && n < 256 ==> -2147483648 <= sk.s1[j][n] && sk.s1[j][n] <= 2147483647
requires forall i int, n int :: 0 <= i && i < maxK && 0 <= n && n < 256 ==> -2147483648 <= sk.s2[i][n] && sk.s2[i][n] <= 2147483647
requires forall i int, n int :: 0 <= i && i < maxK && 0 <= n && n < 256 ==> -2147483648 <= sk.t0[i][n] && sk.t0[i][n] <= 2147483647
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
	initMatrixA(&sc.aHat, &sk.rho, k, l)
	initNTTVecL(&sc.s1Hat, &sk.s1, l)
	initNTTVecK(&sc.s2Hat, &sk.s2, k)
	initNTTVecK(&sc.t0Hat, &sk.t0, k)
	var rIn /*@ @ @*/ [128]byte
	copy(rIn[0:32], sk.key[:] /*@, perm(1/4) @*/)
	copy(rIn[32:64], rnd[:] /*@, perm(1/4) @*/)
	copy(rIn[64:128], mu[:] /*@, perm(1/4) @*/)
	keccak.SumSHAKE256(sc.rhopp[:], rIn[:])
	subtleext.ClearBytes(rIn[:])
}

/*@
pure
decreases
@*/

func validMLDSAGamma1(spec paramSpec) bool {
	return (spec.gamma1 == 131072 && spec.polyZBytes == 576) || (spec.gamma1 == 524288 && spec.polyZBytes == 640)
}

/*@
pure
decreases
@*/

func validMLDSAGamma2(spec paramSpec) bool {
	return (spec.gamma2 == 95232 && spec.polyW1Bytes == 192) || (spec.gamma2 == 261888 && spec.polyW1Bytes == 128)
}

/*@
pure
decreases
@*/

func validMLDSABetaTau(spec paramSpec) bool {
	return 0 <= spec.beta && spec.beta < spec.gamma2 && spec.gamma2 < spec.gamma1 && 0 <= spec.tau && spec.tau <= 256
}

/*@
pure
decreases
@*/

func validSignMuInputs(spec paramSpec, sigLen int) bool {
	return validSigSpec(spec) && validMLDSAKL(spec) && validMLDSAGamma1(spec) && validMLDSAGamma2(spec) &&
		validMLDSABetaTau(spec) && spec.sigSize == spec.ctildeBytes+spec.l*spec.polyZBytes+spec.omega+spec.k &&
		sigLen == spec.sigSize
}

/*@
requires acc(sk, 1/2) && acc(mu, 1/2) && acc(rnd, 1/2)
requires forall j int, n int :: 0 <= j && j < maxL && 0 <= n && n < 256 ==> -2147483648 <= sk.s1[j][n] && sk.s1[j][n] <= 2147483647
requires forall i int, n int :: 0 <= i && i < maxK && 0 <= n && n < 256 ==> -2147483648 <= sk.s2[i][n] && sk.s2[i][n] <= 2147483647
requires forall i int, n int :: 0 <= i && i < maxK && 0 <= n && n < 256 ==> -2147483648 <= sk.t0[i][n] && sk.t0[i][n] <= 2147483647
requires forall i int :: 0 <= i && i < len(sigOut) ==> acc(&sigOut[i])
ensures  acc(sk, 1/2) && acc(mu, 1/2) && acc(rnd, 1/2)
ensures  forall i int :: 0 <= i && i < len(sigOut) ==> acc(&sigOut[i])
@*/

func (sk *expandedSK) signMu(spec paramSpec, mu *[MuSize]byte, rnd *[32]byte, sigOut []byte) {
	if !validSignMuInputs(spec, len(sigOut)) {
		return
	}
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
requires acc(sum, 1/4) && acc(s2, 1/4) && acc(t1Out) && acc(t0Out)
requires forall m int :: 0 <= m && m < 256 ==> -8380416 <= sum[m] && sum[m] <= 8380416 && -4 <= s2[m] && s2[m] <= 4
ensures  acc(sum, 1/4) && acc(s2, 1/4) && acc(t1Out) && acc(t0Out)
@*/

func power2RoundPoly(sum, s2, t1Out, t0Out *poly) {
	//@ invariant 0 <= n && n <= 256 && acc(sum, 1/4) && acc(s2, 1/4) && acc(t1Out) && acc(t0Out)
	//@ invariant forall m int :: 0 <= m && m < 256 ==> -8380416 <= sum[m] && sum[m] <= 8380416 && -4 <= s2[m] && s2[m] <= 4
	for n := 0; n < 256; {
		c := kernels.MLDSAFreeze(sum[n] + s2[n])
		a1, a0 := kernels.MLDSAPower2Round(c)
		t1Out[n] = int32(a1) //nolint:gosec // 10-bit t1
		t0Out[n] = a0
		n++
	}
}

/*@
requires acc(aRow, 1/8) && acc(yHat, 1/8) && acc(wOut) && acc(w1Out)
requires 4 <= spec.l && spec.l <= maxL && (spec.gamma2 == 95232 || spec.gamma2 == 261888)
requires forall c int, n int :: 0 <= c && c < spec.l && 0 <= n && n < 256 ==> -75423753 <= aRow[c][n] && aRow[c][n] <= 75423753 && -75423753 <= yHat[c][n] && yHat[c][n] <= 75423753
ensures  acc(aRow, 1/8) && acc(yHat, 1/8) && acc(wOut) && acc(w1Out)
ensures  forall n int :: 0 <= n && n < 256 ==> -8380416 <= wOut[n] && wOut[n] <= 8380416
@*/

func (spec paramSpec) computeWRow(aRow, yHat *[maxL]poly, wOut *poly, w1Out *[256]uint32) {
	l := spec.l
	if l > maxL {
		return
	}
	*wOut = poly{}
	//@ invariant 0 <= j && j <= l && acc(aRow, 1/8) && acc(yHat, 1/8) && acc(wOut)
	//@ invariant forall c int, n int :: 0 <= c && c < l && 0 <= n && n < 256 ==> -75423753 <= aRow[c][n] && aRow[c][n] <= 75423753 && -75423753 <= yHat[c][n] && yHat[c][n] <= 75423753
	//@ invariant forall n int :: 0 <= n && n < 256 ==> -8380417*int32(j) <= wOut[n] && wOut[n] <= 8380417*int32(j)
	for j := 0; j < l; {
		kernels.MLDSAPointwiseMontAccum((*[256]int32)(wOut), (*[256]int32)(&aRow[j]), (*[256]int32)(&yHat[j]))
		j++
	}
	polyReduce32(wOut)
	kernels.MLDSAINTT((*[256]int32)(wOut))
	//@ invariant 0 <= n && n <= 256 && acc(wOut) && acc(w1Out)
	//@ invariant forall m int :: 0 <= m && m < 256 ==> -8380416 <= wOut[m] && wOut[m] <= 8380416
	for n := 0; n < 256; {
		w1Out[n], _ = decomposeCoeff(kernels.MLDSAFreeze(wOut[n]), spec.gamma2)
		n++
	}
}

/*@
requires acc(&sc.spec, 1/4) && acc(&sc.aHat, 1/4) && acc(&sc.w) && acc(yHat, 1/4) && validSigSpec(sc.spec)
requires (sc.spec.gamma2 == 95232 && sc.spec.polyW1Bytes == 192) || (sc.spec.gamma2 == 261888 && sc.spec.polyW1Bytes == 128)
requires len(w1Packed) == sc.spec.k*sc.spec.polyW1Bytes
requires forall idx int :: 0 <= idx && idx < len(w1Packed) ==> acc(&w1Packed[idx])
requires forall i int, j int, n int :: 0 <= i && i < sc.spec.k && 0 <= j && j < sc.spec.l && 0 <= n && n < 256 ==> -75423753 <= sc.aHat[i][j][n] && sc.aHat[i][j][n] <= 75423753
requires forall j int, n int :: 0 <= j && j < sc.spec.l && 0 <= n && n < 256 ==> -75423753 <= yHat[j][n] && yHat[j][n] <= 75423753
ensures  acc(&sc.spec, 1/4) && acc(&sc.aHat, 1/4) && acc(&sc.w) && acc(yHat, 1/4)
ensures  validSigSpec(sc.spec) && sc.spec == old(sc.spec)
ensures  forall idx int :: 0 <= idx && idx < len(w1Packed) ==> acc(&w1Packed[idx])
ensures  forall i int, n int :: 0 <= i && i < sc.spec.k && 0 <= n && n < 256 ==> -8380416 <= sc.w[i][n] && sc.w[i][n] <= 8380416
@*/

func (sc *signScratch) computeWAndPack(yHat *[maxL]poly, w1Packed []byte) {
	spec := sc.spec
	k, l := spec.k, spec.l
	if k > maxK || l > maxL {
		return
	}
	var w1 /*@ @ @*/ [256]uint32
	//@ invariant 0 <= i && i <= k && acc(&sc.spec, 1/4) && acc(&sc.aHat, 1/4) && acc(&sc.w) && acc(yHat, 1/4) && acc(&w1)
	//@ invariant sc.spec == spec && validSigSpec(spec) && len(w1Packed) == k*spec.polyW1Bytes
	//@ invariant (spec.gamma2 == 95232 && spec.polyW1Bytes == 192) || (spec.gamma2 == 261888 && spec.polyW1Bytes == 128)
	//@ invariant forall idx int :: 0 <= idx && idx < len(w1Packed) ==> acc(&w1Packed[idx])
	//@ invariant forall r int, c int, n int :: 0 <= r && r < k && 0 <= c && c < l && 0 <= n && n < 256 ==> -75423753 <= sc.aHat[r][c][n] && sc.aHat[r][c][n] <= 75423753
	//@ invariant forall c int, n int :: 0 <= c && c < l && 0 <= n && n < 256 ==> -75423753 <= yHat[c][n] && yHat[c][n] <= 75423753
	//@ invariant forall r int, n int :: 0 <= r && r < i && 0 <= n && n < 256 ==> -8380416 <= sc.w[r][n] && sc.w[r][n] <= 8380416
	for i := 0; i < k; {
		spec.computeWRow(&sc.aHat[i], yHat, &sc.w[i], &w1)
		packW1(sliceRange(w1Packed, i*spec.polyW1Bytes, (i+1)*spec.polyW1Bytes), &w1, spec.gamma2)
		i++
	}
	clearW1(&w1)
}

/*@
requires acc(yRow, 1/8) && acc(cs1, 1/8) && acc(zOut)
requires 0 <= spec.beta && spec.beta < spec.gamma1 && spec.gamma1 < 8380417
requires forall m int :: 0 <= m && m < 256 ==> -8380416 <= yRow[m] && yRow[m] <= 8380416 && -8380417 < cs1[m] && cs1[m] < 8380417
ensures  acc(yRow, 1/8) && acc(cs1, 1/8) && acc(zOut)
@*/

func (spec paramSpec) checkZRowNorm(yRow, cs1, zOut *poly) uint32 {
	//@ invariant 0 <= n && n <= 256 && acc(yRow, 1/8) && acc(cs1, 1/8) && acc(zOut)
	//@ invariant forall m int :: 0 <= m && m < 256 ==> -8380416 <= yRow[m] && yRow[m] <= 8380416 && -8380417 < cs1[m] && cs1[m] < 8380417
	for n := 0; n < 256; {
		zOut[n] = kernels.MLDSAReduce32(yRow[n] + cs1[n])
		n++
	}
	return polyCheckNormMask(zOut, spec.gamma1-spec.beta)
}

/*@
requires acc(c, 1/8) && acc(s1Row, 1/8) && acc(yRow, 1/8) && acc(zOut)
requires 0 <= spec.beta && spec.beta < spec.gamma1 && spec.gamma1 < 8380417
requires forall n int :: 0 <= n && n < 256 ==> -75423753 <= c[n] && c[n] <= 75423753 && -75423753 <= s1Row[n] && s1Row[n] <= 75423753 && -8380416 <= yRow[n] && yRow[n] <= 8380416
ensures  acc(c, 1/8) && acc(s1Row, 1/8) && acc(yRow, 1/8) && acc(zOut)
@*/

func (spec paramSpec) computeZRow(c, s1Row, yRow, zOut *poly) uint32 {
	var cs1 /*@ @ @*/ poly
	kernels.MLDSAPointwiseMontAccum((*[256]int32)(&cs1), (*[256]int32)(c), (*[256]int32)(s1Row))
	polyReduce32(&cs1)
	kernels.MLDSAINTT((*[256]int32)(&cs1))
	mask := spec.checkZRowNorm(yRow, &cs1, zOut)
	clearPoly(&cs1)
	return mask
}

/*@
requires acc(&sc.spec, 1/4) && acc(&sc.c, 1/4) && acc(&sc.s1Hat, 1/4) && acc(&sc.z) && acc(y, 1/4)
requires validSigSpec(sc.spec) && 0 <= sc.spec.beta && sc.spec.beta < sc.spec.gamma1 && sc.spec.gamma1 < 8380417
requires forall n int :: 0 <= n && n < 256 ==> -75423753 <= sc.c[n] && sc.c[n] <= 75423753
requires forall j int, n int :: 0 <= j && j < sc.spec.l && 0 <= n && n < 256 ==> -75423753 <= sc.s1Hat[j][n] && sc.s1Hat[j][n] <= 75423753
requires forall j int, n int :: 0 <= j && j < sc.spec.l && 0 <= n && n < 256 ==> -8380416 <= y[j][n] && y[j][n] <= 8380416
ensures  acc(&sc.spec, 1/4) && acc(&sc.c, 1/4) && acc(&sc.s1Hat, 1/4) && acc(&sc.z) && acc(y, 1/4)
@*/

func (sc *signScratch) computeZBadMask(y *[maxL]poly) uint32 {
	spec := sc.spec
	l := spec.l
	if l > maxL {
		return 1
	}
	var zBadMask uint32
	//@ invariant 0 <= j && j <= l && acc(&sc.spec, 1/4) && acc(&sc.c, 1/4) && acc(&sc.s1Hat, 1/4) && acc(&sc.z) && acc(y, 1/4)
	//@ invariant sc.spec == spec
	//@ invariant forall n int :: 0 <= n && n < 256 ==> -75423753 <= sc.c[n] && sc.c[n] <= 75423753
	//@ invariant forall c int, n int :: 0 <= c && c < l && 0 <= n && n < 256 ==> -75423753 <= sc.s1Hat[c][n] && sc.s1Hat[c][n] <= 75423753 && -8380416 <= y[c][n] && y[c][n] <= 8380416
	for j := 0; j < l; {
		zBadMask |= spec.computeZRow(&sc.c, &sc.s1Hat[j], &y[j], &sc.z[j])
		j++
	}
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
	w1Slice := sliceRange(w1Packed[:], 0, spec.k*spec.polyW1Bytes)
	sc.computeWAndPack(&yHat, w1Slice)
	clearPolyL(&yHat)

	xof /*@ @ @*/ := keccak.NewSHAKE256()
	xof.Write(sc.mu[:])
	xof.Write(w1Slice)
	xof.Read(sliceRange(sc.ctilde[:], 0, spec.ctildeBytes))
	xof.Zeroize()
	subtleext.ClearBytes(w1Slice)

	sc.c = sampleInBall(sliceRange(sc.ctilde[:], 0, spec.ctildeBytes), spec.tau)
	kernels.MLDSANTT((*[256]int32)(&sc.c))

	zBadMask := sc.computeZBadMask(&y)
	clearPolyL(&y)
	if subtleext.DeclassifyBool(zBadMask != 0, "mldsa_reject_check") { // pqc:declassify=mldsa_z_rejection_independent
		return false
	}
	return sc.finishAttempt(sigOut)
}

/*@
requires acc(&sc.spec, 1/4) && acc(&sc.c, 1/4) && acc(&sc.w, 1/4) && acc(&sc.s2Hat, 1/4) && acc(&sc.t0Hat, 1/4) && acc(&sc.z, 1/4) && acc(&sc.ctilde, 1/4) && validSigSpec(sc.spec)
requires (sc.spec.k == 4 || sc.spec.k == 6 || sc.spec.k == 8) && (sc.spec.l == 4 || sc.spec.l == 5 || sc.spec.l == 7)
requires (sc.spec.gamma1 == 131072 && sc.spec.polyZBytes == 576) || (sc.spec.gamma1 == 524288 && sc.spec.polyZBytes == 640)
requires (sc.spec.gamma2 == 95232 || sc.spec.gamma2 == 261888) && 0 <= sc.spec.beta && sc.spec.beta < sc.spec.gamma2
requires sc.spec.sigSize == sc.spec.ctildeBytes+sc.spec.l*sc.spec.polyZBytes+sc.spec.omega+sc.spec.k && len(sigOut) == sc.spec.sigSize
requires forall n int :: 0 <= n && n < 256 ==> -75423753 <= sc.c[n] && sc.c[n] <= 75423753
requires forall i int, n int :: 0 <= i && i < sc.spec.k && 0 <= n && n < 256 ==> -8380416 <= sc.w[i][n] && sc.w[i][n] <= 8380416 && -75423753 <= sc.s2Hat[i][n] && sc.s2Hat[i][n] <= 75423753 && -75423753 <= sc.t0Hat[i][n] && sc.t0Hat[i][n] <= 75423753
requires forall i int :: 0 <= i && i < len(sigOut) ==> acc(&sigOut[i])
ensures  acc(&sc.spec, 1/4) && acc(&sc.c, 1/4) && acc(&sc.w, 1/4) && acc(&sc.s2Hat, 1/4) && acc(&sc.t0Hat, 1/4) && acc(&sc.z, 1/4) && acc(&sc.ctilde, 1/4)
ensures  forall i int :: 0 <= i && i < len(sigOut) ==> acc(&sigOut[i])
@*/

func (sc *signScratch) finishAttempt(sigOut []byte) bool {
	if !validSigSpec(sc.spec) {
		return false
	}
	var rMinusCS2 /*@ @ @*/ [maxK]poly
	if subtleext.DeclassifyBool(sc.computeR0BadMask(&rMinusCS2) != 0, "mldsa_reject_check") { // pqc:declassify=mldsa_r0_lowbits_boundary_and_invariance
		clearPolyK(&rMinusCS2)
		return false
	}
	var hints /*@ @ @*/ [maxK][256]uint8
	ct0BadMask, hintBadMask := sc.computeHintsBadMask(&rMinusCS2, &hints)
	ct0Bad := subtleext.DeclassifyBool(ct0BadMask != 0, "mldsa_ct0_reject_check")    // pqc:declassify=mldsa65_87_ct0_never_rejects
	hintBad := subtleext.DeclassifyBool(hintBadMask != 0, "mldsa_hint_reject_check") // pqc:declassify=mldsa_hint_soundness_and_public_reconstruct
	if ct0Bad || hintBad {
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
requires acc(&sc.spec, 1/8) && acc(&sc.ctilde, 1/8) && acc(&sc.z, 1/8) && acc(hints, 1/4) && validSigSpec(sc.spec)
requires (sc.spec.gamma1 == 131072 && sc.spec.polyZBytes == 576) || (sc.spec.gamma1 == 524288 && sc.spec.polyZBytes == 640)
requires len(sigOut) == sc.spec.ctildeBytes+sc.spec.l*sc.spec.polyZBytes+sc.spec.omega+sc.spec.k
requires forall i int :: 0 <= i && i < len(sigOut) ==> acc(&sigOut[i])
ensures  acc(&sc.spec, 1/8) && acc(&sc.ctilde, 1/8) && acc(&sc.z, 1/8) && acc(hints, 1/4)
ensures  forall i int :: 0 <= i && i < len(sigOut) ==> acc(&sigOut[i])
@*/

func (sc *signScratch) encodeSignature(sigOut []byte, hints *[maxK][256]uint8) {
	spec := sc.spec
	l := spec.l
	if !validSigSpec(spec) || l > maxL {
		return
	}
	copy(sliceRange(sigOut, 0, spec.ctildeBytes), sliceRange(sc.ctilde[:], 0, spec.ctildeBytes) /*@, perm(1/16) @*/)
	//@ invariant 0 <= j && j <= l && acc(&sc.z, 1/8)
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
requires acc(wRow, 1/16) && acc(cs2, 1/16) && acc(rOut) && acc(r0Out)
requires (spec.gamma2 == 95232 || spec.gamma2 == 261888) && 0 <= spec.beta && spec.beta < spec.gamma2
requires forall m int :: 0 <= m && m < 256 ==> -8380416 <= wRow[m] && wRow[m] <= 8380416 && -8380417 < cs2[m] && cs2[m] < 8380417
ensures  acc(wRow, 1/16) && acc(cs2, 1/16) && acc(rOut) && acc(r0Out)
ensures  forall m int :: 0 <= m && m < 256 ==> -6283009 <= rOut[m] && rOut[m] <= 6283008
@*/

func (spec paramSpec) checkR0RowNorm(wRow, cs2, rOut, r0Out *poly) uint32 {
	//@ invariant 0 <= n && n <= 256 && acc(wRow, 1/16) && acc(cs2, 1/16) && acc(rOut) && acc(r0Out)
	//@ invariant forall m int :: 0 <= m && m < 256 ==> -8380416 <= wRow[m] && wRow[m] <= 8380416 && -8380417 < cs2[m] && cs2[m] < 8380417
	//@ invariant forall m int :: 0 <= m && m < n ==> -6283009 <= rOut[m] && rOut[m] <= 6283008
	for n := 0; n < 256; {
		v := kernels.MLDSAReduce32(wRow[n] - cs2[n])
		rOut[n] = v
		_, r0Out[n] = decomposeCoeff(kernels.MLDSAFreeze(v), spec.gamma2)
		n++
	}
	return polyCheckNormMask(r0Out, spec.gamma2-spec.beta)
}

/*@
requires acc(c, 1/16) && acc(s2Row, 1/16) && acc(wRow, 1/16) && acc(rOut)
requires (spec.gamma2 == 95232 || spec.gamma2 == 261888) && 0 <= spec.beta && spec.beta < spec.gamma2
requires forall n int :: 0 <= n && n < 256 ==> -75423753 <= c[n] && c[n] <= 75423753 && -75423753 <= s2Row[n] && s2Row[n] <= 75423753 && -8380416 <= wRow[n] && wRow[n] <= 8380416
ensures  acc(c, 1/16) && acc(s2Row, 1/16) && acc(wRow, 1/16) && acc(rOut)
ensures  forall n int :: 0 <= n && n < 256 ==> -6283009 <= rOut[n] && rOut[n] <= 6283008
@*/

func (spec paramSpec) computeR0Row(c, s2Row, wRow, rOut *poly) uint32 {
	var cs2 /*@ @ @*/ poly
	var r0Poly /*@ @ @*/ poly
	kernels.MLDSAPointwiseMontAccum((*[256]int32)(&cs2), (*[256]int32)(c), (*[256]int32)(s2Row))
	polyReduce32(&cs2)
	kernels.MLDSAINTT((*[256]int32)(&cs2))
	mask := spec.checkR0RowNorm(wRow, &cs2, rOut, &r0Poly)
	clearPoly(&cs2)
	clearPoly(&r0Poly)
	return mask
}

/*@
requires acc(&sc.spec, 1/8) && acc(&sc.c, 1/8) && acc(&sc.w, 1/8) && acc(&sc.s2Hat, 1/8) && acc(rMinusCS2) && validSigSpec(sc.spec)
requires (sc.spec.gamma2 == 95232 || sc.spec.gamma2 == 261888) && 0 <= sc.spec.beta && sc.spec.beta < sc.spec.gamma2
requires forall n int :: 0 <= n && n < 256 ==> -75423753 <= sc.c[n] && sc.c[n] <= 75423753
requires forall i int, n int :: 0 <= i && i < sc.spec.k && 0 <= n && n < 256 ==> -8380416 <= sc.w[i][n] && sc.w[i][n] <= 8380416 && -75423753 <= sc.s2Hat[i][n] && sc.s2Hat[i][n] <= 75423753
ensures  acc(&sc.spec, 1/8) && acc(&sc.c, 1/8) && acc(&sc.w, 1/8) && acc(&sc.s2Hat, 1/8) && acc(rMinusCS2) && validSigSpec(sc.spec) && sc.spec == old(sc.spec)
ensures  forall i int, n int :: 0 <= i && i < sc.spec.k && 0 <= n && n < 256 ==> -6283009 <= rMinusCS2[i][n] && rMinusCS2[i][n] <= 6283008
@*/

func (sc *signScratch) computeR0BadMask(rMinusCS2 *[maxK]poly) uint32 {
	spec := sc.spec
	k := spec.k
	if k > maxK {
		return 1
	}
	var badMask uint32
	//@ invariant 0 <= i && i <= k && acc(&sc.spec, 1/8) && acc(&sc.c, 1/8) && acc(&sc.w, 1/8) && acc(&sc.s2Hat, 1/8) && acc(rMinusCS2)
	//@ invariant sc.spec == spec && forall m int :: 0 <= m && m < 256 ==> -75423753 <= sc.c[m] && sc.c[m] <= 75423753
	//@ invariant forall r int, m int :: 0 <= r && r < k && 0 <= m && m < 256 ==> -8380416 <= sc.w[r][m] && sc.w[r][m] <= 8380416 && -75423753 <= sc.s2Hat[r][m] && sc.s2Hat[r][m] <= 75423753
	//@ invariant forall r int, n int :: 0 <= r && r < i && 0 <= n && n < 256 ==> -6283009 <= rMinusCS2[r][n] && rMinusCS2[r][n] <= 6283008
	for i := 0; i < k; {
		badMask |= spec.computeR0Row(&sc.c, &sc.s2Hat[i], &sc.w[i], &rMinusCS2[i])
		i++
	}
	return badMask
}

type hintRowScratch struct {
	negCT0 poly
	wPrime poly
}

/*@
requires acc(ct0) && acc(rRow, 1/16) && acc(hs) && acc(hOut)
requires spec.gamma2 == 95232 || spec.gamma2 == 261888
requires forall m int :: 0 <= m && m < 256 ==> -8380417 < ct0[m] && ct0[m] < 8380417 && -6283009 <= rRow[m] && rRow[m] <= 6283008
ensures  acc(ct0) && acc(rRow, 1/16) && acc(hs) && acc(hOut)
ensures  forall n int :: 0 <= n && n < 256 ==> 0 <= hOut[n] && hOut[n] <= 1
@*/

func (spec paramSpec) checkHintsRowMask(ct0, rRow *poly, hs *hintRowScratch, hOut *[256]uint8) (uint32, int) {
	//@ invariant 0 <= n && n <= 256 && acc(ct0) && acc(rRow, 1/16) && acc(hs)
	//@ invariant forall m int :: 0 <= m && m < 256 ==> -8380417 < ct0[m] && ct0[m] < 8380417 && -6283009 <= rRow[m] && rRow[m] <= 6283008
	//@ invariant forall m int :: 0 <= m && m < n ==> hs.wPrime[m] <= 12566017 && hs.wPrime[m]+hs.negCT0[m] <= 18849026
	for n := 0; n < 256; {
		v := kernels.MLDSAReduce32(ct0[n])
		ct0[n] = v
		hs.negCT0[n] = -v
		hs.wPrime[n] = rRow[n] + v
		n++
	}
	mask := polyCheckNormMask(ct0, spec.gamma2)
	cnt := makePolyHints(hOut, &hs.negCT0, &hs.wPrime, spec.gamma2)
	return mask, cnt
}

/*@
requires acc(c, 1/16) && acc(t0Row, 1/16) && acc(rRow, 1/16) && acc(hOut)
requires spec.gamma2 == 95232 || spec.gamma2 == 261888
requires forall n int :: 0 <= n && n < 256 ==> -75423753 <= c[n] && c[n] <= 75423753 && -75423753 <= t0Row[n] && t0Row[n] <= 75423753 && -6283009 <= rRow[n] && rRow[n] <= 6283008
ensures  acc(c, 1/16) && acc(t0Row, 1/16) && acc(rRow, 1/16) && acc(hOut)
ensures  forall n int :: 0 <= n && n < 256 ==> 0 <= hOut[n] && hOut[n] <= 1
@*/

func (spec paramSpec) computeHintsRow(c, t0Row, rRow *poly, hOut *[256]uint8) (uint32, int) {
	var ct0 /*@ @ @*/ poly
	var hs /*@ @ @*/ hintRowScratch
	kernels.MLDSAPointwiseMontAccum((*[256]int32)(&ct0), (*[256]int32)(c), (*[256]int32)(t0Row))
	polyReduce32(&ct0)
	kernels.MLDSAINTT((*[256]int32)(&ct0))
	mask, cnt := spec.checkHintsRowMask(&ct0, rRow, &hs, hOut)
	clearPoly(&ct0)
	clearPoly(&hs.negCT0)
	clearPoly(&hs.wPrime)
	return mask, cnt
}

/*@
requires acc(&sc.spec, 1/8) && acc(&sc.c, 1/8) && acc(&sc.t0Hat, 1/8) && acc(rMinusCS2, 1/4) && acc(hints) && validSigSpec(sc.spec)
requires sc.spec.gamma2 == 95232 || sc.spec.gamma2 == 261888
requires forall n int :: 0 <= n && n < 256 ==> -75423753 <= sc.c[n] && sc.c[n] <= 75423753
requires forall i int, n int :: 0 <= i && i < sc.spec.k && 0 <= n && n < 256 ==> -75423753 <= sc.t0Hat[i][n] && sc.t0Hat[i][n] <= 75423753 && -6283009 <= rMinusCS2[i][n] && rMinusCS2[i][n] <= 6283008
ensures  acc(&sc.spec, 1/8) && acc(&sc.c, 1/8) && acc(&sc.t0Hat, 1/8) && acc(rMinusCS2, 1/4) && acc(hints) && validSigSpec(sc.spec) && sc.spec == old(sc.spec)
ensures  forall i int, n int :: 0 <= i && i < sc.spec.k && 0 <= n && n < 256 ==> 0 <= hints[i][n] && hints[i][n] <= 1
@*/

func (sc *signScratch) computeHintsBadMask(rMinusCS2 *[maxK]poly, hints *[maxK][256]uint8) (uint32, uint32) {
	spec := sc.spec
	k := spec.k
	if k > maxK {
		return 1, 1
	}
	var ct0BadMask uint32
	hintCount := 0
	//@ invariant 0 <= i && i <= k && acc(&sc.spec, 1/8) && acc(&sc.c, 1/8) && acc(&sc.t0Hat, 1/8) && acc(rMinusCS2, 1/4) && acc(hints)
	//@ invariant sc.spec == spec && forall m int :: 0 <= m && m < 256 ==> -75423753 <= sc.c[m] && sc.c[m] <= 75423753
	//@ invariant forall r int, m int :: 0 <= r && r < k && 0 <= m && m < 256 ==> -75423753 <= sc.t0Hat[r][m] && sc.t0Hat[r][m] <= 75423753 && -6283009 <= rMinusCS2[r][m] && rMinusCS2[r][m] <= 6283008
	//@ invariant forall r int, n int :: 0 <= r && r < i && 0 <= n && n < 256 ==> 0 <= hints[r][n] && hints[r][n] <= 1
	for i := 0; i < k; {
		rowMask, rowCnt := spec.computeHintsRow(&sc.c, &sc.t0Hat[i], &rMinusCS2[i], &hints[i])
		ct0BadMask |= rowMask
		hintCount += rowCnt
		i++
	}
	// Sign bit of (spec.omega - hintCount) is 1 iff hintCount > spec.omega.
	hintBadMask := uint32((int32(spec.omega) - int32(hintCount)) >> 31) //nolint:gosec // hintCount <= 256*8
	return ct0BadMask, hintBadMask
}
