package mldsa

import (
	"gosuda.org/pqc/internal/keccak"
	"gosuda.org/pqc/internal/kernels"
	"gosuda.org/pqc/internal/subtleext"
)

// Layer 1 Gobra-subset cleanroom FIPS 204 core (ML-DSA-44/65/87):
// key generation, encoding/decoding, and polynomial helpers.
// Signing, verification, and sampling cores live in core_verified_sign.go,
// core_verified_verify.go, and core_verified_sample.go.

const (
	maxK             = 8
	maxL             = 7
	mldsaRModQ int64 = 4193792 // 2^32 mod q; MLDSAMontgomeryReduce(int64(x)*mldsaRModQ) == x on [-4096, 4096]
)

type expandedSK struct {
	rho [32]byte
	key [32]byte
	tr  [64]byte
	s1  [maxL]poly
	s2  [maxK]poly
	t0  [maxK]poly
}

/*@
requires true
ensures  (0 <= lo && lo <= hi && hi <= len(b)) ==> (len(res) == hi - lo && forall i int :: 0 <= i && i < hi - lo ==> &res[i] == &b[lo+i])
ensures  !(0 <= lo && lo <= hi && hi <= len(b)) ==> res == nil
@*/

func sliceRange(b []byte, lo, hi int) (res []byte) {
	if lo < 0 || hi < lo || hi > len(b) {
		return nil
	}
	return b[lo:hi]
}

/*@
pure
decreases
@*/

func validDims(spec paramSpec) bool {
	return spec.k >= 4 && spec.k <= maxK && spec.l >= 4 && spec.l <= maxL
}

/*@
pure
decreases
@*/

func validSigBounds(spec paramSpec) bool {
	return spec.beta >= 0 && spec.omega >= 0 && spec.omega <= 128 &&
		spec.polyZBytes >= 0 && spec.polyZBytes <= 640
}

/*@
pure
decreases
@*/

func validSigSpec(spec paramSpec) bool {
	return validDims(spec) && validSigBounds(spec) &&
		spec.ctildeBytes >= 0 && spec.ctildeBytes <= 64 &&
		spec.polyW1Bytes >= 0 && spec.polyW1Bytes <= 192
}

/*@
pure
decreases
@*/

func validMLDSAKL(spec paramSpec) bool {
	return (spec.k == 4 || spec.k == 6 || spec.k == 8) && (spec.l == 4 || spec.l == 5 || spec.l == 7)
}

/*@
pure
decreases
@*/

func validMLDSAEta(spec paramSpec) bool {
	return (spec.eta == 2 && spec.polyEtaBytes == 96) || (spec.eta == 4 && spec.polyEtaBytes == 128)
}

/*@
pure
decreases
@*/

func validMLDSASKSpec(spec paramSpec) bool {
	return validMLDSAKL(spec) && validMLDSAEta(spec) &&
		spec.skSize == 128+(spec.l+spec.k)*spec.polyEtaBytes+spec.k*polyT0Bytes
}

/*@
pure
decreases
@*/

func validMLDSAKeyGenInputs(spec paramSpec, pkLen, skLen int) bool {
	return validMLDSASKSpec(spec) && spec.pkSize == 32+spec.k*polyT1Bytes && pkLen == spec.pkSize && skLen == spec.skSize
}

/*@
pure
decreases
@*/

func validMLDSADerivePKInputs(spec paramSpec, pkLen int) bool {
	return validMLDSAKL(spec) && pkLen == 32+spec.k*polyT1Bytes
}

// copyReducePoly copies src into dst while reducing every coefficient modulo q into (-q, q)
// using constant-time Montgomery reduction (identity on valid key coefficients in [-4096, 4096]).
/*@
requires acc(dst) && acc(src, 1/8)
requires forall n int :: 0 <= n && n < 256 ==> -2147483648 <= src[n] && src[n] <= 2147483647
ensures  acc(dst) && acc(src, 1/8)
ensures  forall n int :: 0 <= n && n < 256 ==> -8380417 < dst[n] && dst[n] < 8380417
@*/

func copyReducePoly(dst, src *poly) {
	//@ invariant 0 <= n && n <= 256 && acc(dst) && acc(src, 1/8)
	//@ invariant forall m int :: 0 <= m && m < 256 ==> -2147483648 <= src[m] && src[m] <= 2147483647
	//@ invariant forall m int :: 0 <= m && m < n ==> -8380417 < dst[m] && dst[m] < 8380417
	for n := 0; n < 256; {
		dst[n] = kernels.MLDSAMontgomeryReduce(int64(src[n]) * mldsaRModQ)
		n++
	}
}

/*@
requires acc(p) && forall n int :: 0 <= n && n < 256 ==> p[n] <= 2143289343
ensures  acc(p) && forall n int :: 0 <= n && n < 256 ==> -6283009 <= p[n] && p[n] <= 6283008
@*/

func polyReduce32(p *poly) {
	//@ invariant 0 <= n && n <= 256 && acc(p)
	//@ invariant forall k int :: 0 <= k && k < n ==> -6283009 <= p[k] && p[k] <= 6283008
	//@ invariant forall k int :: n <= k && k < 256 ==> p[k] <= 2143289343
	for n := 0; n < 256; {
		p[n] = kernels.MLDSAReduce32(p[n])
		n++
	}
}

// polyCheckNormMask returns 0xFFFFFFFF if any |p[i]| >= bound, and 0 otherwise, without secret branches.
/*@
requires acc(p, 1/16) && 0 < bound && bound < 8380417
ensures  acc(p, 1/16)
@*/

func polyCheckNormMask(p *poly, bound int32) uint32 {
	var bad int32
	//@ invariant 0 <= i && i <= 256 && acc(p, 1/16)
	for i := 0; i < 256; {
		x := p[i]
		mask := x >> 31
		absX := (x ^ mask) - mask
		bad |= (bound - 1 - absX) >> 31
		i++
	}
	return uint32(bad)
}

/*@
requires 0 <= r && r < 8380417 && (gamma2 == 95232 || gamma2 == 261888)
ensures  (gamma2 == 95232 ==> 0 <= r1 && r1 < 44 && -95232 <= r0 && r0 <= 95232)
ensures  (gamma2 == 261888 ==> 0 <= r1 && r1 < 16 && -261888 <= r0 && r0 <= 261888)
@*/

func decomposeCoeff(r uint32, gamma2 int32) (r1 uint32, r0 int32) {
	if gamma2 == 95232 {
		return kernels.MLDSADecompose95232(r)
	}
	return kernels.MLDSADecompose261888(r)
}

/*@
requires 0 <= hint && hint <= 1 && 0 <= r && r < 8380417 && (gamma2 == 95232 || gamma2 == 261888)
ensures  (gamma2 == 95232 ==> 0 <= r1 && r1 < 44) && (gamma2 == 261888 ==> 0 <= r1 && r1 < 16)
@*/

func useHintCoeff(hint uint8, r uint32, gamma2 int32) (r1 uint32) {
	if gamma2 == 95232 {
		return kernels.MLDSAUseHint95232(hint, r)
	}
	return kernels.MLDSAUseHint261888(hint, r)
}

/*@
requires acc(hOut) && acc(z, 1/16) && acc(r, 1/16) && (gamma2 == 95232 || gamma2 == 261888)
requires forall i int :: 0 <= i && i < 256 ==> r[i] <= 2143289343 && r[i]+z[i] <= 2143289343
ensures  acc(hOut) && acc(z, 1/16) && acc(r, 1/16) && 0 <= count && count <= 256
ensures  forall i int :: 0 <= i && i < 256 ==> 0 <= hOut[i] && hOut[i] <= 1
@*/

func makePolyHints(hOut *[256]uint8, z, r *poly, gamma2 int32) (count int) {
	count = 0
	//@ invariant 0 <= i && i <= 256 && 0 <= count && count <= i && acc(hOut) && acc(z, 1/16) && acc(r, 1/16)
	//@ invariant forall k int :: 0 <= k && k < 256 ==> r[k] <= 2143289343 && r[k]+z[k] <= 2143289343
	//@ invariant forall k int :: 0 <= k && k < i ==> 0 <= hOut[k] && hOut[k] <= 1
	for i := 0; i < 256; {
		rCanon := kernels.MLDSAFreeze(r[i])
		rzCanon := kernels.MLDSAFreeze(r[i] + z[i])
		r1, _ := decomposeCoeff(rCanon, gamma2)
		v1, _ := decomposeCoeff(rzCanon, gamma2)
		nz := subtleext.IsNonZeroU32(r1 ^ v1)
		hOut[i] = nz
		count += int(nz)
		i++
	}
	return count
}

/*@
requires acc(rho, 1/8) && acc(out) && (l == 4 || l == 5 || l == 7)
ensures  acc(rho, 1/8) && acc(out)
ensures  forall j int, n int :: 0 <= j && j < l && 0 <= n && n < 256 ==> 0 <= out[j][n] && out[j][n] < 8380417
@*/

func expandARow(rho *[32]byte, row uint8, l int, out *[maxL]poly) {
	var batch /*@ @ @*/ [4]poly
	rejNTTPoly4x(rho, [4]uint8{0, 1, 2, 3}, [4]uint8{row, row, row, row}, &batch)
	out[0] = batch[0]
	out[1] = batch[1]
	out[2] = batch[2]
	out[3] = batch[3]
	if l == 5 {
		out[4] = rejNTTPoly(rho, 4, row)
		return
	}
	if l == 7 {
		batch = [4]poly{}
		rejNTTPoly4x(rho, [4]uint8{4, 5, 6, 6}, [4]uint8{row, row, row, row}, &batch)
		out[4] = batch[0]
		out[5] = batch[1]
		out[6] = batch[2]
	}
}

/*@
requires (spec.k == 4 || spec.k == 6 || spec.k == 8) && (spec.l == 4 || spec.l == 5 || spec.l == 7)
requires (spec.eta == 2 || spec.eta == 4) && acc(rhop, 1/2) && acc(sk) && acc(s1Hat)
ensures  acc(rhop, 1/2) && acc(sk) && acc(s1Hat)
ensures  forall j int, n int :: 0 <= j && j < spec.l && 0 <= n && n < 256 ==> -75423753 <= s1Hat[j][n] && s1Hat[j][n] <= 75423753
ensures  forall i int, n int :: 0 <= i && i < spec.k && 0 <= n && n < 256 ==> -spec.eta <= sk.s2[i][n] && sk.s2[i][n] <= spec.eta
@*/

func sampleKeyPolys(spec paramSpec, rhop *[64]byte, sk *expandedSK, s1Hat *[maxL]poly) {
	k, l := spec.k, spec.l
	if k > maxK || l > maxL {
		return
	}
	//@ invariant 0 <= j && j <= l && acc(rhop, 1/2) && acc(sk) && acc(s1Hat)
	//@ invariant forall r int, n int :: 0 <= r && r < j && 0 <= n && n < 256 ==> -75423753 <= s1Hat[r][n] && s1Hat[r][n] <= 75423753
	for j := 0; j < l; {
		sk.s1[j] = rejBoundedPoly(rhop, uint16(j), spec.eta)
		s1Hat[j] = sk.s1[j]
		kernels.MLDSANTT((*[256]int32)(&s1Hat[j]))
		j++
	}
	//@ invariant 0 <= i && i <= k && acc(rhop, 1/2) && acc(sk)
	//@ invariant forall r int, n int :: 0 <= r && r < i && 0 <= n && n < 256 ==> -spec.eta <= sk.s2[r][n] && sk.s2[r][n] <= spec.eta
	for i := 0; i < k; {
		sk.s2[i] = rejBoundedPoly(rhop, uint16(l+i), spec.eta) //nolint:gosec // l+i < 15
		i++
	}
}

/*@
requires (spec.l == 4 || spec.l == 5 || spec.l == 7) && acc(rho, 1/4) && acc(s1Hat, 1/4) && acc(sum)
requires forall j int, n int :: 0 <= j && j < spec.l && 0 <= n && n < 256 ==> -75423753 <= s1Hat[j][n] && s1Hat[j][n] <= 75423753
ensures  acc(rho, 1/4) && acc(s1Hat, 1/4) && acc(sum)
ensures  forall n int :: 0 <= n && n < 256 ==> -8380416 <= sum[n] && sum[n] <= 8380416
@*/

func (spec paramSpec) computeRowAS1(rho *[32]byte, row uint8, s1Hat *[maxL]poly, sum *poly) {
	l := spec.l
	if l < 4 || l > maxL {
		return
	}
	var rowA /*@ @ @*/ [maxL]poly
	expandARow(rho, row, l, &rowA)
	*sum = poly{}
	//@ invariant 0 <= j && j <= l && acc(&rowA) && acc(s1Hat, 1/4) && acc(sum)
	//@ invariant forall r int, n int :: 0 <= r && r < l && 0 <= n && n < 256 ==> 0 <= rowA[r][n] && rowA[r][n] < 8380417 && -75423753 <= s1Hat[r][n] && s1Hat[r][n] <= 75423753
	//@ invariant forall n int :: 0 <= n && n < 256 ==> -8380417*int32(j) <= sum[n] && sum[n] <= 8380417*int32(j)
	for j := 0; j < l; {
		kernels.MLDSAPointwiseMontAccum((*[256]int32)(sum), (*[256]int32)(&rowA[j]), (*[256]int32)(&s1Hat[j]))
		j++
	}
	polyReduce32(sum)
	kernels.MLDSAINTT((*[256]int32)(sum))
}

/*@
requires (spec.k == 4 || spec.k == 6 || spec.k == 8) && (spec.l == 4 || spec.l == 5 || spec.l == 7)
requires (spec.eta == 2 || spec.eta == 4)
requires acc(&sk.rho, 1/2) && acc(&sk.s2, 1/2) && acc(&sk.t0) && acc(s1Hat, 1/2) && acc(t1)
requires forall j int, m int :: 0 <= j && j < spec.l && 0 <= m && m < 256 ==> -75423753 <= s1Hat[j][m] && s1Hat[j][m] <= 75423753
requires forall r int, m int :: 0 <= r && r < spec.k && 0 <= m && m < 256 ==> -spec.eta <= sk.s2[r][m] && sk.s2[r][m] <= spec.eta
ensures  acc(&sk.rho, 1/2) && acc(&sk.s2, 1/2) && acc(&sk.t0) && acc(s1Hat, 1/2) && acc(t1)
@*/

func keyGenComputeT(spec paramSpec, sk *expandedSK, s1Hat *[maxL]poly, t1 *[maxK]poly) {
	k, l := spec.k, spec.l
	if k > maxK || l > maxL {
		return
	}
	var sum /*@ @ @*/ poly
	//@ invariant 0 <= i && i <= k && acc(&sk.rho, 1/2) && acc(&sk.s2, 1/2) && acc(&sk.t0) && acc(s1Hat, 1/2) && acc(t1) && acc(&sum)
	//@ invariant forall j int, m int :: 0 <= j && j < l && 0 <= m && m < 256 ==> -75423753 <= s1Hat[j][m] && s1Hat[j][m] <= 75423753
	//@ invariant forall r int, m int :: 0 <= r && r < k && 0 <= m && m < 256 ==> -spec.eta <= sk.s2[r][m] && sk.s2[r][m] <= spec.eta
	for i := 0; i < k; {
		spec.computeRowAS1(&sk.rho, uint8(i), s1Hat, &sum)
		power2RoundPoly(&sum, &sk.s2[i], &t1[i], &sk.t0[i])
		i++
	}
	clearPoly(&sum)
}

/*@
requires acc(xi, 1/2)
requires forall i int :: 0 <= i && i < len(pkOut) ==> acc(&pkOut[i])
requires forall i int :: 0 <= i && i < len(skOut) ==> acc(&skOut[i])
ensures  acc(xi, 1/2)
ensures  forall i int :: 0 <= i && i < len(pkOut) ==> acc(&pkOut[i])
ensures  forall i int :: 0 <= i && i < len(skOut) ==> acc(&skOut[i])
@*/

func keyGenInternal(spec paramSpec, xi *[SeedSize]byte, pkOut, skOut []byte) {
	if !validMLDSAKeyGenInputs(spec, len(pkOut), len(skOut)) {
		return
	}
	k, l := spec.k, spec.l
	var hIn /*@ @ @*/ [SeedSize + 2]byte
	copy(hIn[:SeedSize], xi[:] /*@, perm(1/2) @*/)
	hIn[SeedSize] = byte(k)   //nolint:gosec // k in {4,6,8}
	hIn[SeedSize+1] = byte(l) //nolint:gosec // l in {4,5,7}
	var hOut /*@ @ @*/ [128]byte
	keccak.SumSHAKE256(hOut[:], hIn[:])

	var sk /*@ @ @*/ expandedSK
	var rhop /*@ @ @*/ [64]byte
	copy(sk.rho[:], hOut[:32] /*@, perm(1/2) @*/)
	copy(rhop[:], hOut[32:96] /*@, perm(1/2) @*/)
	copy(sk.key[:], hOut[96:128] /*@, perm(1/2) @*/)

	var s1Hat /*@ @ @*/ [maxL]poly
	sampleKeyPolys(spec, &rhop, &sk, &s1Hat)

	var t1 /*@ @ @*/ [maxK]poly
	keyGenComputeT(spec, &sk, &s1Hat, &t1)

	encodePK(spec, pkOut, &sk.rho, &t1)
	keccak.SumSHAKE256(sk.tr[:], pkOut)
	sk.encode(spec, skOut)
	clearPolyL(&s1Hat)
	subtleext.ClearBytes(hIn[:])
	subtleext.ClearBytes(hOut[:])
	subtleext.ClearBytes(rhop[:])
	clearExpandedSK(&sk)
}

/*@
requires (spec.k == 4 || spec.k == 6 || spec.k == 8) && len(pkOut) == 32+spec.k*polyT1Bytes
requires acc(rho, 1/4) && acc(t1, 1/4) && forall i int :: 0 <= i && i < len(pkOut) ==> acc(&pkOut[i])
ensures  acc(rho, 1/4) && acc(t1, 1/4) && forall i int :: 0 <= i && i < len(pkOut) ==> acc(&pkOut[i])
@*/

func encodePK(spec paramSpec, pkOut []byte, rho *[32]byte, t1 *[maxK]poly) {
	k := spec.k
	if k < 4 || k > maxK || len(pkOut) < 32 {
		return
	}
	copy(pkOut[:32], rho[:] /*@, perm(1/8) @*/)
	//@ invariant 0 <= i && i <= k && acc(t1, 1/4) && forall idx int :: 0 <= idx && idx < len(pkOut) ==> acc(&pkOut[idx])
	for i := 0; i < k; {
		packT1(sliceRange(pkOut, 32+i*polyT1Bytes, 32+(i+1)*polyT1Bytes), &t1[i])
		i++
	}
}

/*@
requires acc(sk, 1/4) && (spec.k == 4 || spec.k == 6 || spec.k == 8) && (spec.l == 4 || spec.l == 5 || spec.l == 7)
requires (spec.eta == 2 && spec.polyEtaBytes == 96) || (spec.eta == 4 && spec.polyEtaBytes == 128)
requires len(skOut) == 128+(spec.l+spec.k)*spec.polyEtaBytes+spec.k*polyT0Bytes
requires forall i int :: 0 <= i && i < len(skOut) ==> acc(&skOut[i])
ensures  acc(sk, 1/4) && forall i int :: 0 <= i && i < len(skOut) ==> acc(&skOut[i])
@*/

func (sk *expandedSK) encode(spec paramSpec, skOut []byte) {
	k, l, etaB := spec.k, spec.l, spec.polyEtaBytes
	if k < 0 || k > maxK || l < 0 || l > maxL || len(skOut) < 128 {
		return
	}
	//@ invariant 0 <= idx && idx <= 32 && acc(sk, 1/4) && forall m int :: 0 <= m && m < len(skOut) ==> acc(&skOut[m])
	for idx := 0; idx < 32; {
		skOut[idx] = sk.rho[idx]
		skOut[32+idx] = sk.key[idx]
		idx++
	}
	//@ invariant 0 <= idx && idx <= 64 && acc(sk, 1/4) && forall m int :: 0 <= m && m < len(skOut) ==> acc(&skOut[m])
	for idx := 0; idx < 64; {
		skOut[64+idx] = sk.tr[idx]
		idx++
	}
	s2Base := 128 + l*etaB
	t0Base := s2Base + k*etaB
	spec.packEtaL(skOut, 128, &sk.s1)
	spec.packEtaK(skOut, s2Base, &sk.s2)
	//@ invariant 0 <= i && i <= k && acc(sk, 1/4) && forall idx int :: 0 <= idx && idx < len(skOut) ==> acc(&skOut[idx])
	for i := 0; i < k; {
		packT0(sliceRange(skOut, t0Base+i*polyT0Bytes, t0Base+(i+1)*polyT0Bytes), &sk.t0[i])
		i++
	}
}

/*@
requires (spec.l == 4 || spec.l == 5 || spec.l == 7)
requires (spec.eta == 2 && spec.polyEtaBytes == 96) || (spec.eta == 4 && spec.polyEtaBytes == 128)
requires 0 <= base && base+spec.l*spec.polyEtaBytes <= len(dst)
requires acc(vec, 1/8) && forall i int :: 0 <= i && i < len(dst) ==> acc(&dst[i])
ensures  acc(vec, 1/8) && forall i int :: 0 <= i && i < len(dst) ==> acc(&dst[i])
@*/

func (spec paramSpec) packEtaL(dst []byte, base int, vec *[maxL]poly) {
	l := spec.l
	if l < 0 || l > maxL {
		return
	}
	etaB := spec.polyEtaBytes
	//@ invariant 0 <= i && i <= l && acc(vec, 1/8)
	//@ invariant forall k int :: 0 <= k && k < len(dst) ==> acc(&dst[k])
	for i := 0; i < l; {
		packEta(sliceRange(dst, base+i*etaB, base+(i+1)*etaB), &vec[i], spec.eta)
		i++
	}
}

/*@
requires (spec.k == 4 || spec.k == 6 || spec.k == 8)
requires (spec.eta == 2 && spec.polyEtaBytes == 96) || (spec.eta == 4 && spec.polyEtaBytes == 128)
requires 0 <= base && base+spec.k*spec.polyEtaBytes <= len(dst)
requires acc(vec, 1/8) && forall i int :: 0 <= i && i < len(dst) ==> acc(&dst[i])
ensures  acc(vec, 1/8) && forall i int :: 0 <= i && i < len(dst) ==> acc(&dst[i])
@*/

func (spec paramSpec) packEtaK(dst []byte, base int, vec *[maxK]poly) {
	k := spec.k
	if k < 0 || k > maxK {
		return
	}
	etaB := spec.polyEtaBytes
	//@ invariant 0 <= i && i <= k && acc(vec, 1/8)
	//@ invariant forall m int :: 0 <= m && m < len(dst) ==> acc(&dst[m])
	for i := 0; i < k; {
		packEta(sliceRange(dst, base+i*etaB, base+(i+1)*etaB), &vec[i], spec.eta)
		i++
	}
}

/*@
requires (spec.l == 4 || spec.l == 5 || spec.l == 7)
requires (spec.eta == 2 && spec.polyEtaBytes == 96) || (spec.eta == 4 && spec.polyEtaBytes == 128)
requires 0 <= base && base+spec.l*spec.polyEtaBytes <= len(src)
requires acc(dst) && forall i int :: 0 <= i && i < len(src) ==> acc(&src[i], 1/2)
ensures  acc(dst) && forall i int :: 0 <= i && i < len(src) ==> acc(&src[i], 1/2)
ensures  ok ==> forall i int, n int :: 0 <= i && i < spec.l && 0 <= n && n < 256 ==> -spec.eta <= dst[i][n] && dst[i][n] <= spec.eta
@*/

func (spec paramSpec) unpackEtaL(dst *[maxL]poly, src []byte, base int) (ok bool) {
	l := spec.l
	if l < 0 || l > maxL {
		return false
	}
	etaB := spec.polyEtaBytes
	//@ invariant 0 <= i && i <= l && acc(dst)
	//@ invariant forall k int :: 0 <= k && k < len(src) ==> acc(&src[k], 1/2)
	//@ invariant forall r int, n int :: 0 <= r && r < i && 0 <= n && n < 256 ==> -spec.eta <= dst[r][n] && dst[r][n] <= spec.eta
	for i := 0; i < l; {
		if !unpackEta(&dst[i], sliceRange(src, base+i*etaB, base+(i+1)*etaB), spec.eta) {
			return false
		}
		i++
	}
	return true
}

/*@
requires (spec.k == 4 || spec.k == 6 || spec.k == 8)
requires (spec.eta == 2 && spec.polyEtaBytes == 96) || (spec.eta == 4 && spec.polyEtaBytes == 128)
requires 0 <= base && base+spec.k*spec.polyEtaBytes <= len(src)
requires acc(dst) && forall i int :: 0 <= i && i < len(src) ==> acc(&src[i], 1/2)
ensures  acc(dst) && forall i int :: 0 <= i && i < len(src) ==> acc(&src[i], 1/2)
ensures  ok ==> forall i int, n int :: 0 <= i && i < spec.k && 0 <= n && n < 256 ==> -spec.eta <= dst[i][n] && dst[i][n] <= spec.eta
@*/

func (spec paramSpec) unpackEtaK(dst *[maxK]poly, src []byte, base int) (ok bool) {
	k := spec.k
	if k < 0 || k > maxK {
		return false
	}
	etaB := spec.polyEtaBytes
	//@ invariant 0 <= i && i <= k && acc(dst)
	//@ invariant forall m int :: 0 <= m && m < len(src) ==> acc(&src[m], 1/2)
	//@ invariant forall r int, n int :: 0 <= r && r < i && 0 <= n && n < 256 ==> -spec.eta <= dst[r][n] && dst[r][n] <= spec.eta
	for i := 0; i < k; {
		if !unpackEta(&dst[i], sliceRange(src, base+i*etaB, base+(i+1)*etaB), spec.eta) {
			return false
		}
		i++
	}
	return true
}

/*@
requires acc(&out.rho) && acc(&out.key) && acc(&out.tr) && len(sk) >= 128
requires forall i int :: 0 <= i && i < len(sk) ==> acc(&sk[i], 1/2)
ensures  acc(&out.rho) && acc(&out.key) && acc(&out.tr)
ensures  forall i int :: 0 <= i && i < len(sk) ==> acc(&sk[i], 1/2)
@*/

func copySKHeaderFrom(out *expandedSK, sk []byte) {
	if len(sk) < 128 {
		return
	}
	//@ invariant 0 <= idx && idx <= 32 && acc(&out.rho) && acc(&out.key) && forall m int :: 0 <= m && m < len(sk) ==> acc(&sk[m], 1/2)
	for idx := 0; idx < 32; {
		out.rho[idx] = sk[idx]
		out.key[idx] = sk[32+idx]
		idx++
	}
	//@ invariant 0 <= idx && idx <= 64 && acc(&out.tr) && forall m int :: 0 <= m && m < len(sk) ==> acc(&sk[m], 1/2)
	for idx := 0; idx < 64; {
		out.tr[idx] = sk[64+idx]
		idx++
	}
}

/*@
requires acc(out)
requires forall i int :: 0 <= i && i < len(sk) ==> acc(&sk[i], 1/2)
ensures  acc(out) && forall i int :: 0 <= i && i < len(sk) ==> acc(&sk[i], 1/2)
ensures  ok ==> validMLDSASKSpec(spec)
ensures  ok ==> forall j int, n int :: 0 <= j && j < spec.l && 0 <= n && n < 256 ==> -spec.eta <= out.s1[j][n] && out.s1[j][n] <= spec.eta
ensures  ok ==> forall i int, n int :: 0 <= i && i < spec.k && 0 <= n && n < 256 ==> -spec.eta <= out.s2[i][n] && out.s2[i][n] <= spec.eta && -4096 < out.t0[i][n] && out.t0[i][n] <= 4096
@*/

func decodeSK(spec paramSpec, sk []byte, out *expandedSK) (ok bool) {
	if !validMLDSASKSpec(spec) || len(sk) != spec.skSize {
		return false
	}
	k, l, etaB := spec.k, spec.l, spec.polyEtaBytes
	if k > maxK { // BCE guard for fixed-size out.t0
		return false
	}
	copySKHeaderFrom(out, sk)
	s2Base := 128 + l*etaB
	t0Base := s2Base + k*etaB
	if !spec.unpackEtaL(&out.s1, sk, 128) || !spec.unpackEtaK(&out.s2, sk, s2Base) {
		return false
	}
	//@ invariant 0 <= i && i <= k && acc(out)
	//@ invariant forall idx int :: 0 <= idx && idx < len(sk) ==> acc(&sk[idx], 1/2)
	//@ invariant forall j int, n int :: 0 <= j && j < l && 0 <= n && n < 256 ==> -spec.eta <= out.s1[j][n] && out.s1[j][n] <= spec.eta
	//@ invariant forall r int, n int :: 0 <= r && r < k && 0 <= n && n < 256 ==> -spec.eta <= out.s2[r][n] && out.s2[r][n] <= spec.eta
	//@ invariant forall r int, n int :: 0 <= r && r < i && 0 <= n && n < 256 ==> -4096 < out.t0[r][n] && out.t0[r][n] <= 4096
	for i := 0; i < k; {
		unpackT0(&out.t0[i], sliceRange(sk, t0Base+i*polyT0Bytes, t0Base+(i+1)*polyT0Bytes))
		i++
	}
	return true
}

// derivePKFromExpandedSK recomputes pkOut and verifies that sk.t0 matches Power2Round(A*s1 + s2) in constant time.
/*@
requires acc(sk, 1/2)
requires forall j int, n int :: 0 <= j && j < maxL && 0 <= n && n < 256 ==> -2147483648 <= sk.s1[j][n] && sk.s1[j][n] <= 2147483647
requires forall i int, n int :: 0 <= i && i < maxK && 0 <= n && n < 256 ==> -2147483648 <= sk.s2[i][n] && sk.s2[i][n] <= 2147483647
requires forall idx int :: 0 <= idx && idx < len(pkOut) ==> acc(&pkOut[idx])
ensures  acc(sk, 1/2) && forall idx int :: 0 <= idx && idx < len(pkOut) ==> acc(&pkOut[idx])
@*/

func derivePKFromExpandedSK(spec paramSpec, sk *expandedSK, pkOut []byte) bool {
	if !validMLDSADerivePKInputs(spec, len(pkOut)) {
		return false
	}
	k, l := spec.k, spec.l
	if k > maxK || l > maxL { // BCE guard for fixed-size poly vectors
		return false
	}
	var s1Hat /*@ @ @*/ [maxL]poly
	//@ invariant 0 <= j && j <= l && acc(sk, 1/2) && acc(&s1Hat)
	//@ invariant forall c int, n int :: 0 <= c && c < maxL && 0 <= n && n < 256 ==> -2147483648 <= sk.s1[c][n] && sk.s1[c][n] <= 2147483647
	//@ invariant forall r int, n int :: 0 <= r && r < maxK && 0 <= n && n < 256 ==> -2147483648 <= sk.s2[r][n] && sk.s2[r][n] <= 2147483647
	//@ invariant forall r int, n int :: 0 <= r && r < j && 0 <= n && n < 256 ==> -75423753 <= s1Hat[r][n] && s1Hat[r][n] <= 75423753
	for j := 0; j < l; {
		copyReducePoly(&s1Hat[j], &sk.s1[j])
		kernels.MLDSANTT((*[256]int32)(&s1Hat[j]))
		j++
	}
	var t1 /*@ @ @*/ [maxK]poly
	var sum /*@ @ @*/ poly
	var t0Diff int32
	//@ invariant 0 <= i && i <= k && acc(sk, 1/2) && acc(&s1Hat) && acc(&t1) && acc(&sum)
	//@ invariant forall j int, m int :: 0 <= j && j < l && 0 <= m && m < 256 ==> -75423753 <= s1Hat[j][m] && s1Hat[j][m] <= 75423753
	//@ invariant forall r int, m int :: 0 <= r && r < maxK && 0 <= m && m < 256 ==> -2147483648 <= sk.s2[r][m] && sk.s2[r][m] <= 2147483647
	for i := 0; i < k; {
		spec.computeRowAS1(&sk.rho, uint8(i), &s1Hat, &sum)
		//@ invariant 0 <= n && n <= 256 && acc(sk, 1/2) && acc(&t1) && acc(&sum)
		//@ invariant forall m int :: 0 <= m && m < 256 ==> -8380416 <= sum[m] && sum[m] <= 8380416
		//@ invariant forall r int, m int :: 0 <= r && r < maxK && 0 <= m && m < 256 ==> -2147483648 <= sk.s2[r][m] && sk.s2[r][m] <= 2147483647
		for n := 0; n < 256; {
			s2Red := kernels.MLDSAMontgomeryReduce(int64(sk.s2[i][n]) * mldsaRModQ)
			c := kernels.MLDSAFreeze(sum[n] + s2Red)
			a1, a0 := kernels.MLDSAPower2Round(c)
			t1[i][n] = int32(a1) //nolint:gosec // 10-bit t1
			t0Diff |= a0 ^ sk.t0[i][n]
			n++
		}
		i++
	}
	encodePK(spec, pkOut, &sk.rho, &t1)
	clearPoly(&sum)
	clearPolyL(&s1Hat)
	return ctEqualZeroI32(t0Diff)
}
