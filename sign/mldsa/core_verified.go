package mldsa

import (
	"gosuda.org/pqc/internal/keccak"
	"gosuda.org/pqc/internal/kernels"
	"gosuda.org/pqc/internal/subtleext"
)

// Layer 1 Gobra-subset cleanroom FIPS 204 core (ML-DSA-44/65/87):
// key generation, encoding/decoding, verification, and polynomial helpers.

const (
	maxK = 8
	maxL = 7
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
requires acc(p, 1/16) && 0 < bound && bound < 8380417
ensures  acc(p, 1/16)
@*/

func polyCheckNorm(p *poly, bound int32) bool {
	return polyCheckNormMask(p, bound) != 0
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
requires (spec.k == 4 || spec.k == 6 || spec.k == 8) && (spec.l == 4 || spec.l == 5 || spec.l == 7)
requires (spec.eta == 2 && spec.polyEtaBytes == 96) || (spec.eta == 4 && spec.polyEtaBytes == 128)
requires spec.pkSize == 32+spec.k*polyT1Bytes && spec.skSize == 128+(spec.l+spec.k)*spec.polyEtaBytes+spec.k*polyT0Bytes
requires acc(xi, 1/2) && len(pkOut) == spec.pkSize && len(skOut) == spec.skSize
requires forall i int :: 0 <= i && i < len(pkOut) ==> acc(&pkOut[i])
requires forall i int :: 0 <= i && i < len(skOut) ==> acc(&skOut[i])
ensures  acc(xi, 1/2)
ensures  forall i int :: 0 <= i && i < len(pkOut) ==> acc(&pkOut[i])
ensures  forall i int :: 0 <= i && i < len(skOut) ==> acc(&skOut[i])
@*/

func keyGenInternal(spec paramSpec, xi *[SeedSize]byte, pkOut, skOut []byte) {
	k, l := spec.k, spec.l
	if k > maxK || l > maxL {
		return
	}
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
requires acc(out) && (spec.k == 4 || spec.k == 6 || spec.k == 8) && (spec.l == 4 || spec.l == 5 || spec.l == 7)
requires (spec.eta == 2 && spec.polyEtaBytes == 96) || (spec.eta == 4 && spec.polyEtaBytes == 128)
requires spec.skSize == 128+(spec.l+spec.k)*spec.polyEtaBytes+spec.k*polyT0Bytes
requires forall i int :: 0 <= i && i < len(sk) ==> acc(&sk[i], 1/2)
ensures  acc(out) && forall i int :: 0 <= i && i < len(sk) ==> acc(&sk[i], 1/2)
ensures  ok ==> forall j int, n int :: 0 <= j && j < spec.l && 0 <= n && n < 256 ==> -spec.eta <= out.s1[j][n] && out.s1[j][n] <= spec.eta
ensures  ok ==> forall i int, n int :: 0 <= i && i < spec.k && 0 <= n && n < 256 ==> -spec.eta <= out.s2[i][n] && out.s2[i][n] <= spec.eta && -4096 < out.t0[i][n] && out.t0[i][n] <= 4096
@*/

func decodeSK(spec paramSpec, sk []byte, out *expandedSK) (ok bool) {
	k, l, etaB := spec.k, spec.l, spec.polyEtaBytes
	if k < 0 || k > maxK || l < 0 || l > maxL || len(sk) != spec.skSize {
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
requires acc(sk, 1/2) && (spec.k == 4 || spec.k == 6 || spec.k == 8) && (spec.l == 4 || spec.l == 5 || spec.l == 7)
requires len(pkOut) == 32+spec.k*polyT1Bytes
requires forall j int, n int :: 0 <= j && j < spec.l && 0 <= n && n < 256 ==> -8380416 <= sk.s1[j][n] && sk.s1[j][n] <= 8380416
requires forall i int, n int :: 0 <= i && i < spec.k && 0 <= n && n < 256 ==> -8380416 <= sk.s2[i][n] && sk.s2[i][n] <= 8380416
requires forall idx int :: 0 <= idx && idx < len(pkOut) ==> acc(&pkOut[idx])
ensures  acc(sk, 1/2) && forall idx int :: 0 <= idx && idx < len(pkOut) ==> acc(&pkOut[idx])
@*/

func derivePKFromExpandedSK(spec paramSpec, sk *expandedSK, pkOut []byte) bool {
	k, l := spec.k, spec.l
	if k > maxK || l > maxL {
		return false
	}
	var s1Hat /*@ @ @*/ [maxL]poly
	//@ invariant 0 <= j && j <= l && acc(sk, 1/2) && acc(&s1Hat)
	//@ invariant forall c int, n int :: 0 <= c && c < l && 0 <= n && n < 256 ==> -8380416 <= sk.s1[c][n] && sk.s1[c][n] <= 8380416
	//@ invariant forall r int, n int :: 0 <= r && r < k && 0 <= n && n < 256 ==> -8380416 <= sk.s2[r][n] && sk.s2[r][n] <= 8380416
	//@ invariant forall r int, n int :: 0 <= r && r < j && 0 <= n && n < 256 ==> -75423753 <= s1Hat[r][n] && s1Hat[r][n] <= 75423753
	for j := 0; j < l; {
		s1Hat[j] = sk.s1[j]
		kernels.MLDSANTT((*[256]int32)(&s1Hat[j]))
		j++
	}
	var t1 /*@ @ @*/ [maxK]poly
	var sum /*@ @ @*/ poly
	var t0Diff int32
	//@ invariant 0 <= i && i <= k && acc(sk, 1/2) && acc(&s1Hat) && acc(&t1) && acc(&sum)
	//@ invariant forall j int, m int :: 0 <= j && j < l && 0 <= m && m < 256 ==> -75423753 <= s1Hat[j][m] && s1Hat[j][m] <= 75423753
	//@ invariant forall r int, m int :: 0 <= r && r < k && 0 <= m && m < 256 ==> -8380416 <= sk.s2[r][m] && sk.s2[r][m] <= 8380416
	for i := 0; i < k; {
		spec.computeRowAS1(&sk.rho, uint8(i), &s1Hat, &sum)
		//@ invariant 0 <= n && n <= 256 && acc(sk, 1/2) && acc(&t1) && acc(&sum)
		//@ invariant forall m int :: 0 <= m && m < 256 ==> -8380416 <= sum[m] && sum[m] <= 8380416
		//@ invariant forall r int, m int :: 0 <= r && r < k && 0 <= m && m < 256 ==> -8380416 <= sk.s2[r][m] && sk.s2[r][m] <= 8380416
		for n := 0; n < 256; {
			c := kernels.MLDSAFreeze(sum[n] + sk.s2[i][n])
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

/*@
requires (spec.k == 4 || spec.k == 6 || spec.k == 8) && (spec.l == 4 || spec.l == 5 || spec.l == 7)
requires validSigSpec(spec) && spec.pkSize == 32+spec.k*polyT1Bytes
requires (spec.gamma1 == 131072 && spec.polyZBytes == 576) || (spec.gamma1 == 524288 && spec.polyZBytes == 640)
requires (spec.gamma2 == 95232 && spec.polyW1Bytes == 192) || (spec.gamma2 == 261888 && spec.polyW1Bytes == 128)
requires 0 <= spec.beta && spec.beta < spec.gamma1 && 0 <= spec.tau && spec.tau <= 256
requires spec.sigSize == spec.ctildeBytes+spec.l*spec.polyZBytes+spec.omega+spec.k
requires acc(mu, 1/2)
requires forall i int :: 0 <= i && i < len(pkBytes) ==> acc(&pkBytes[i], 1/2)
requires forall i int :: 0 <= i && i < len(sig) ==> acc(&sig[i], 1/2)
ensures  acc(mu, 1/2)
ensures  forall i int :: 0 <= i && i < len(pkBytes) ==> acc(&pkBytes[i], 1/2)
ensures  forall i int :: 0 <= i && i < len(sig) ==> acc(&sig[i], 1/2)
@*/

func verifyMuInternal(spec paramSpec, pkBytes []byte, mu *[MuSize]byte, sig []byte) bool {
	if !validSigSpec(spec) || len(pkBytes) != spec.pkSize || len(sig) != spec.sigSize {
		return false
	}
	var z /*@ @ @*/ [maxL]poly
	var hints /*@ @ @*/ [maxK][256]uint8
	if !decodeSigForVerify(spec, sig, &z, &hints) {
		return false
	}
	ctilde := sliceRange(sig, 0, spec.ctildeBytes)
	c /*@ @ @*/ := sampleInBall(ctilde, spec.tau)
	kernels.MLDSANTT((*[256]int32)(&c))

	var w1Packed /*@ @ @*/ [maxK * 192]byte
	w1Slice := sliceRange(w1Packed[:], 0, spec.k*spec.polyW1Bytes)
	recomputeW1Packed(w1RecomputeArgs{spec: spec, pkBytes: pkBytes, c: &c, z: &z, hints: &hints}, w1Slice)

	var gotCtilde /*@ @ @*/ [64]byte
	gotSlice := sliceRange(gotCtilde[:], 0, spec.ctildeBytes)
	xof /*@ @ @*/ := keccak.NewSHAKE256()
	xof.Write(mu[:])
	xof.Write(w1Slice)
	xof.Read(gotSlice)
	xof.Zeroize()
	return ctEqualBytes(gotSlice, ctilde)
}

type w1RecomputeArgs struct {
	spec    paramSpec
	pkBytes []byte
	c       *poly
	z       *[maxL]poly
	hints   *[maxK][256]uint8
}

/*@
requires validSigSpec(spec) && (spec.gamma1 == 131072 && spec.polyZBytes == 576 || spec.gamma1 == 524288 && spec.polyZBytes == 640)
requires 0 <= spec.beta && spec.beta < spec.gamma1 && len(sig) == spec.ctildeBytes+spec.l*spec.polyZBytes+spec.omega+spec.k
requires acc(z) && acc(hints) && forall i int :: 0 <= i && i < len(sig) ==> acc(&sig[i], 1/2)
ensures  acc(z) && acc(hints) && forall i int :: 0 <= i && i < len(sig) ==> acc(&sig[i], 1/2)
ensures  ok ==> forall j int, n int :: 0 <= j && j < spec.l && 0 <= n && n < 256 ==> -75423753 <= z[j][n] && z[j][n] <= 75423753
ensures  ok ==> forall i int, n int :: 0 <= i && i < spec.k && 0 <= n && n < 256 ==> 0 <= hints[i][n] && hints[i][n] <= 1
@*/

func decodeSigForVerify(spec paramSpec, sig []byte, z *[maxL]poly, hints *[maxK][256]uint8) (ok bool) {
	l := spec.l
	if !validSigSpec(spec) || l > maxL {
		return false
	}
	//@ invariant 0 <= j && j <= l && acc(z) && forall idx int :: 0 <= idx && idx < len(sig) ==> acc(&sig[idx], 1/2)
	//@ invariant forall r int, n int :: 0 <= r && r < j && 0 <= n && n < 256 ==> -75423753 <= z[r][n] && z[r][n] <= 75423753
	for j := 0; j < l; {
		off := spec.ctildeBytes + j*spec.polyZBytes
		zSlice := sliceRange(sig, off, off+spec.polyZBytes)
		if len(zSlice) != spec.polyZBytes {
			return false
		}
		unpackZ(&z[j], zSlice, spec.gamma1)
		if polyCheckNorm(&z[j], spec.gamma1-spec.beta) {
			return false
		}
		kernels.MLDSANTT((*[256]int32)(&z[j]))
		j++
	}
	hintOff := spec.ctildeBytes + l*spec.polyZBytes
	return unpackHints(hints, sliceRange(sig, hintOff, len(sig)), spec.k, spec.omega)
}

/*@
requires acc(args.c, 1/4) && acc(args.z, 1/4) && acc(args.hints, 1/4) && acc(rho, 1/4)
requires (args.spec.k == 4 || args.spec.k == 6 || args.spec.k == 8) && (args.spec.l == 4 || args.spec.l == 5 || args.spec.l == 7)
requires 0 <= i && i < args.spec.k && args.spec.pkSize == 32+args.spec.k*polyT1Bytes
requires (args.spec.gamma2 == 95232 && args.spec.polyW1Bytes == 192) || (args.spec.gamma2 == 261888 && args.spec.polyW1Bytes == 128)
requires len(args.pkBytes) == args.spec.pkSize && len(out) == args.spec.k*args.spec.polyW1Bytes
requires forall n int :: 0 <= n && n < 256 ==> -75423753 <= args.c[n] && args.c[n] <= 75423753
requires forall j int, n int :: 0 <= j && j < args.spec.l && 0 <= n && n < 256 ==> -75423753 <= args.z[j][n] && args.z[j][n] <= 75423753
requires forall n int :: 0 <= n && n < 256 ==> 0 <= args.hints[i][n] && args.hints[i][n] <= 1
requires forall k int :: 0 <= k && k < len(args.pkBytes) ==> acc(&args.pkBytes[k], 1/4)
requires forall k int :: 0 <= k && k < len(out) ==> acc(&out[k])
ensures  acc(args.c, 1/4) && acc(args.z, 1/4) && acc(args.hints, 1/4) && acc(rho, 1/4)
ensures  forall k int :: 0 <= k && k < len(args.pkBytes) ==> acc(&args.pkBytes[k], 1/4)
ensures  forall k int :: 0 <= k && k < len(out) ==> acc(&out[k])
@*/

func recomputeW1Row(args w1RecomputeArgs, rho *[32]byte, i int, out []byte) {
	spec := args.spec
	l := spec.l
	if l > maxL || i < 0 || i >= maxK {
		return
	}
	var t1 /*@ @ @*/ poly
	var az /*@ @ @*/ poly
	var ct1 /*@ @ @*/ poly
	var rowA /*@ @ @*/ [maxL]poly
	unpackT1(&t1, sliceRange(args.pkBytes, 32+i*polyT1Bytes, 32+(i+1)*polyT1Bytes))
	expandARow(rho, uint8(i), l, &rowA)
	//@ invariant 0 <= j && j <= l && acc(&az) && acc(&rowA) && acc(args.z, 1/4)
	//@ invariant forall r int, m int :: 0 <= r && r < l && 0 <= m && m < 256 ==> 0 <= rowA[r][m] && rowA[r][m] < 8380417 && -75423753 <= args.z[r][m] && args.z[r][m] <= 75423753
	//@ invariant forall m int :: 0 <= m && m < 256 ==> -8380417*int32(j) <= az[m] && az[m] <= 8380417*int32(j)
	for j := 0; j < l; {
		kernels.MLDSAPointwiseMontAccum((*[256]int32)(&az), (*[256]int32)(&rowA[j]), (*[256]int32)(&args.z[j]))
		j++
	}
	//@ invariant 0 <= n && n <= 256 && acc(&t1)
	//@ invariant forall m int :: 0 <= m && m < n ==> 0 <= t1[m] && t1[m] < 8380417
	//@ invariant forall m int :: n <= m && m < 256 ==> 0 <= t1[m] && t1[m] < 1024
	for n := 0; n < 256; {
		t1[n] *= 8192
		n++
	}
	kernels.MLDSANTT((*[256]int32)(&t1))
	kernels.MLDSAPointwiseMontAccum((*[256]int32)(&ct1), (*[256]int32)(args.c), (*[256]int32)(&t1))
	//@ invariant 0 <= n && n <= 256 && acc(&az) && acc(&ct1)
	//@ invariant forall m int :: 0 <= m && m < n ==> -6283009 <= az[m] && az[m] <= 6283008
	//@ invariant forall m int :: n <= m && m < 256 ==> -8380417*int32(l) <= az[m] && az[m] <= 8380417*int32(l)
	//@ invariant forall m int :: 0 <= m && m < 256 ==> -8380417 < ct1[m] && ct1[m] < 8380417
	for n := 0; n < 256; {
		az[n] = kernels.MLDSAReduce32(az[n] - ct1[n])
		n++
	}
	kernels.MLDSAINTT((*[256]int32)(&az))
	var w1 /*@ @ @*/ [256]uint32
	//@ invariant 0 <= n && n <= 256 && acc(&az) && acc(&w1) && acc(args.hints, 1/4)
	//@ invariant forall m int :: 0 <= m && m < 256 ==> -8380417 < az[m] && az[m] < 8380417 && 0 <= args.hints[i][m] && args.hints[i][m] <= 1
	for n := 0; n < 256; {
		w1[n] = useHintCoeff(args.hints[i][n], kernels.MLDSAFreeze(az[n]), spec.gamma2)
		n++
	}
	packW1(sliceRange(out, i*spec.polyW1Bytes, (i+1)*spec.polyW1Bytes), &w1, spec.gamma2)
}

/*@
requires acc(args.c, 1/2) && acc(args.z, 1/2) && acc(args.hints, 1/2)
requires (args.spec.k == 4 || args.spec.k == 6 || args.spec.k == 8) && (args.spec.l == 4 || args.spec.l == 5 || args.spec.l == 7)
requires args.spec.pkSize == 32+args.spec.k*polyT1Bytes
requires (args.spec.gamma2 == 95232 && args.spec.polyW1Bytes == 192) || (args.spec.gamma2 == 261888 && args.spec.polyW1Bytes == 128)
requires len(args.pkBytes) == args.spec.pkSize && len(out) == args.spec.k*args.spec.polyW1Bytes
requires forall n int :: 0 <= n && n < 256 ==> -75423753 <= args.c[n] && args.c[n] <= 75423753
requires forall j int, n int :: 0 <= j && j < args.spec.l && 0 <= n && n < 256 ==> -75423753 <= args.z[j][n] && args.z[j][n] <= 75423753
requires forall i int, n int :: 0 <= i && i < args.spec.k && 0 <= n && n < 256 ==> 0 <= args.hints[i][n] && args.hints[i][n] <= 1
requires forall k int :: 0 <= k && k < len(args.pkBytes) ==> acc(&args.pkBytes[k], 1/2)
requires forall k int :: 0 <= k && k < len(out) ==> acc(&out[k])
ensures  acc(args.c, 1/2) && acc(args.z, 1/2) && acc(args.hints, 1/2)
ensures  forall k int :: 0 <= k && k < len(args.pkBytes) ==> acc(&args.pkBytes[k], 1/2)
ensures  forall k int :: 0 <= k && k < len(out) ==> acc(&out[k])
@*/

func recomputeW1Packed(args w1RecomputeArgs, out []byte) {
	spec := args.spec
	pkBytes := args.pkBytes
	if !validSigSpec(spec) || len(pkBytes) < 32 {
		return
	}
	var rho /*@ @ @*/ [32]byte
	copy(rho[:], pkBytes[:32] /*@, perm(1/2) @*/)
	//@ invariant 0 <= i && i <= spec.k && len(args.pkBytes) == spec.pkSize && len(out) == spec.k*spec.polyW1Bytes
	//@ invariant acc(args.c, 1/2) && acc(args.z, 1/2) && acc(args.hints, 1/2) && acc(&rho)
	//@ invariant forall n int :: 0 <= n && n < 256 ==> -75423753 <= args.c[n] && args.c[n] <= 75423753
	//@ invariant forall j int, n int :: 0 <= j && j < spec.l && 0 <= n && n < 256 ==> -75423753 <= args.z[j][n] && args.z[j][n] <= 75423753
	//@ invariant forall r int, n int :: 0 <= r && r < spec.k && 0 <= n && n < 256 ==> 0 <= args.hints[r][n] && args.hints[r][n] <= 1
	//@ invariant forall idx int :: 0 <= idx && idx < len(args.pkBytes) ==> acc(&args.pkBytes[idx], 1/2)
	//@ invariant forall idx int :: 0 <= idx && idx < len(out) ==> acc(&out[idx])
	for i := 0; i < spec.k; {
		recomputeW1Row(args, &rho, i, out)
		i++
	}
}

/*@
requires acc(tr, 1/2) && len(ctxStr) <= 255
requires forall i int :: 0 <= i && i < len(msg) ==> acc(&msg[i], 1/2)
ensures  acc(tr, 1/2) && forall i int :: 0 <= i && i < len(msg) ==> acc(&msg[i], 1/2)
@*/

func computePureMu(tr *[64]byte, ctxStr string, msg []byte) [MuSize]byte {
	var mu /*@ @ @*/ [MuSize]byte
	xof /*@ @ @*/ := keccak.NewSHAKE256()
	xof.Write(tr[:])
	var hdr /*@ @ @*/ [2]byte
	hdr[0] = 0x00
	hdr[1] = byte(len(ctxStr)) //nolint:gosec // validated <= 255
	xof.Write(hdr[:])
	xof.Write([]byte(ctxStr))
	xof.Write(msg)
	xof.Read(mu[:])
	xof.Zeroize()
	return mu
}

/*@
requires acc(tr, 1/2) && acc(oid, 1/2) && len(ctxStr) <= 255
requires forall i int :: 0 <= i && i < len(digest) ==> acc(&digest[i], 1/2)
ensures  acc(tr, 1/2) && acc(oid, 1/2) && forall i int :: 0 <= i && i < len(digest) ==> acc(&digest[i], 1/2)
@*/

func computeHashMu(tr *[64]byte, ctxStr string, oid *[11]byte, digest []byte) [MuSize]byte {
	var mu /*@ @ @*/ [MuSize]byte
	xof /*@ @ @*/ := keccak.NewSHAKE256()
	xof.Write(tr[:])
	var hdr /*@ @ @*/ [2]byte
	hdr[0] = 0x01
	hdr[1] = byte(len(ctxStr)) //nolint:gosec // validated <= 255
	xof.Write(hdr[:])
	xof.Write([]byte(ctxStr))
	xof.Write(oid[:])
	xof.Write(digest)
	xof.Read(mu[:])
	xof.Zeroize()
	return mu
}
