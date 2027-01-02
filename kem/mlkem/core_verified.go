package mlkem

import (
	"gosuda.org/pqc/internal/keccak"
	"gosuda.org/pqc/internal/kernels"
	"gosuda.org/pqc/internal/subtleext"
)

// Layer 1 Gobra-subset cleanroom FIPS 203 core: free of locks, syscalls, clear(),
// Go 1.22 range-over-int, and heap allocations.

const maxK = 4

type poly = [256]int16

/*@
requires acc(dst) && acc(a, 1/4) && acc(b, 1/4)
requires forall i int :: 0 <= i && i < 256 ==> -16383 <= a[i] && a[i] <= 16383 && -16383 <= b[i] && b[i] <= 16383
ensures  acc(dst) && acc(a, 1/4) && acc(b, 1/4)
ensures  forall i int :: 0 <= i && i < 256 ==> -1664 <= dst[i] && dst[i] <= 1664
@*/

func polyAdd(dst, a, b *poly) {
	//@ invariant 0 <= i && i <= 256 && acc(dst) && acc(a, 1/4) && acc(b, 1/4)
	//@ invariant forall k int :: 0 <= k && k < 256 ==> -16383 <= a[k] && a[k] <= 16383 && -16383 <= b[k] && b[k] <= 16383
	//@ invariant forall k int :: 0 <= k && k < i ==> -1664 <= dst[k] && dst[k] <= 1664
	for i := 0; i < 256; {
		dst[i] = kernels.BarrettReduce(a[i] + b[i])
		i++
	}
}

/*@
requires acc(dst) && acc(b, 1/4)
requires forall i int :: 0 <= i && i < 256 ==> -16383 <= dst[i] && dst[i] <= 16383 && -16383 <= b[i] && b[i] <= 16383
ensures  acc(dst) && acc(b, 1/4)
ensures  forall i int :: 0 <= i && i < 256 ==> -1664 <= dst[i] && dst[i] <= 1664
@*/

func polyAddInPlace(dst, b *poly) {
	//@ invariant 0 <= i && i <= 256 && acc(dst) && acc(b, 1/4)
	//@ invariant forall k int :: i <= k && k < 256 ==> -16383 <= dst[k] && dst[k] <= 16383
	//@ invariant forall k int :: 0 <= k && k < 256 ==> -16383 <= b[k] && b[k] <= 16383
	//@ invariant forall k int :: 0 <= k && k < i ==> -1664 <= dst[k] && dst[k] <= 1664
	for i := 0; i < 256; {
		dst[i] = kernels.BarrettReduce(dst[i] + b[i])
		i++
	}
}

/*@
requires acc(dst) && acc(a, 1/4)
requires forall i int :: 0 <= i && i < 256 ==> -16383 <= dst[i] && dst[i] <= 16383 && -16383 <= a[i] && a[i] <= 16383
ensures  acc(dst) && acc(a, 1/4)
ensures  forall i int :: 0 <= i && i < 256 ==> -1664 <= dst[i] && dst[i] <= 1664
@*/

func polySubFromInPlace(dst, a *poly) {
	//@ invariant 0 <= i && i <= 256 && acc(dst) && acc(a, 1/4)
	//@ invariant forall k int :: i <= k && k < 256 ==> -16383 <= dst[k] && dst[k] <= 16383
	//@ invariant forall k int :: 0 <= k && k < 256 ==> -16383 <= a[k] && a[k] <= 16383
	//@ invariant forall k int :: 0 <= k && k < i ==> -1664 <= dst[k] && dst[k] <= 1664
	for i := 0; i < 256; {
		dst[i] = kernels.BarrettReduce(a[i] - dst[i])
		i++
	}
}

/*@
requires acc(rho, 1/2) && 2 <= k && k <= maxK && acc(mat)
requires forall i int, j int, n int :: 0 <= i && i < maxK && 0 <= j && j < maxK && 0 <= n && n < 256 ==> 0 <= mat[i][j][n] && mat[i][j][n] < 3329
ensures  acc(rho, 1/2) && acc(mat)
ensures  forall i int, j int, n int :: 0 <= i && i < maxK && 0 <= j && j < maxK && 0 <= n && n < 256 ==> 0 <= mat[i][j][n] && mat[i][j][n] < 3329
@*/

func sampleMatrixA(rho *[32]byte, k int, transpose bool, mat *[maxK][maxK]poly) {
	if k < 0 || k > maxK {
		return
	}
	var mb /*@ @ @*/ matBatch
	//@ invariant 0 <= r && r <= k && acc(rho, 1/2) && acc(mat) && acc(&mb) && 0 <= mb.pending && mb.pending < 4
	//@ invariant forall l int :: 0 <= l && l < int(mb.pending) ==> 0 <= mb.outR[l] && mb.outR[l] < 4 && 0 <= mb.outC[l] && mb.outC[l] < 4
	//@ invariant forall i int, j int, n int :: 0 <= i && i < maxK && 0 <= j && j < maxK && 0 <= n && n < 256 ==> 0 <= mat[i][j][n] && mat[i][j][n] < 3329
	for r := 0; r < k; {
		//@ invariant 0 <= c && c <= k && acc(rho, 1/2) && acc(mat) && acc(&mb) && 0 <= mb.pending && mb.pending < 4
		//@ invariant forall l int :: 0 <= l && l < int(mb.pending) ==> 0 <= mb.outR[l] && mb.outR[l] < 4 && 0 <= mb.outC[l] && mb.outC[l] < 4
		//@ invariant forall i int, j int, n int :: 0 <= i && i < maxK && 0 <= j && j < maxK && 0 <= n && n < 256 ==> 0 <= mat[i][j][n] && mat[i][j][n] < 3329
		for c := 0; c < k; {
			mb.push(r, c, transpose)
			if mb.pending == 4 {
				mb.flush4(rho, mat)
			}
			c++
		}
		r++
	}
	flushMatrixTail(rho, &mb, mat)
}

/*@
requires acc(rho, 1/2) && acc(mb, 1/2) && acc(mat) && 0 <= mb.pending && mb.pending < 4
requires forall l int :: 0 <= l && l < int(mb.pending) ==> 0 <= mb.outR[l] && mb.outR[l] < 4 && 0 <= mb.outC[l] && mb.outC[l] < 4
requires forall i int, j int, n int :: 0 <= i && i < maxK && 0 <= j && j < maxK && 0 <= n && n < 256 ==> 0 <= mat[i][j][n] && mat[i][j][n] < 3329
ensures  acc(rho, 1/2) && acc(mb, 1/2) && acc(mat)
ensures  forall i int, j int, n int :: 0 <= i && i < maxK && 0 <= j && j < maxK && 0 <= n && n < 256 ==> 0 <= mat[i][j][n] && mat[i][j][n] < 3329
@*/

func flushMatrixTail(rho *[32]byte, mb *matBatch, mat *[maxK][maxK]poly) {
	//@ invariant 0 <= lane && lane <= 4 && acc(rho, 1/2) && acc(mb, 1/2) && acc(mat) && 0 <= mb.pending && mb.pending < 4
	//@ invariant forall l int :: 0 <= l && l < int(mb.pending) ==> 0 <= mb.outR[l] && mb.outR[l] < 4 && 0 <= mb.outC[l] && mb.outC[l] < 4
	//@ invariant forall i int, j int, n int :: 0 <= i && i < maxK && 0 <= j && j < maxK && 0 <= n && n < 256 ==> 0 <= mat[i][j][n] && mat[i][j][n] < 3329
	for lane := uint8(0); lane < mb.pending && lane < 4; {
		rr := mb.outR[lane]
		cc := mb.outC[lane]
		if rr < maxK && cc < maxK {
			mat[rr][cc] = sampleNTT(rho, mb.cols[lane], mb.rows[lane])
		}
		lane++
	}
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

func validDKLayout(spec paramSpec, dkLen int) bool {
	return spec.k >= 2 && spec.k <= maxK && spec.dkPKELen == 384*spec.k && spec.pkSize == 384*spec.k+32 && dkLen >= spec.dkPKELen+spec.pkSize+64
}

/*@
pure
decreases
@*/

func validPKESpec(spec paramSpec) bool {
	return spec.k >= 2 && spec.k <= maxK && (spec.du == 10 || spec.du == 11) && (spec.dv == 4 || spec.dv == 5)
}

/*@
pure
decreases
@*/

func validKeyGenInputs(spec paramSpec, ekLen, dkLen int) bool {
	return validDKLayout(spec, dkLen) && (spec.eta1 == 2 || spec.eta1 == 3) && ekLen == spec.pkSize && dkLen == spec.dkSize
}

/*@
pure
decreases
@*/

func validEncapsInputs(spec paramSpec, ekLen, ctLen int) bool {
	return validPKESpec(spec) && (spec.eta1 == 2 || spec.eta1 == 3) && ekLen == 384*spec.k+32 && ctLen == 32*spec.du*spec.k+32*spec.dv
}

/*@
pure
decreases
@*/

func validDecapsInputs(spec paramSpec, dkLen, ctLen int) bool {
	return validDKLayout(spec, dkLen) && validEncapsInputs(spec, 384*spec.k+32, ctLen) && spec.ctSize == ctLen && spec.ctSize <= MLKEM1024CiphertextSize && dkLen == spec.dkSize
}

/*@
requires forall i int :: 0 <= i && i < len(dk) ==> acc(&dk[i], 1/2)
ensures  forall i int :: 0 <= i && i < len(dk) ==> acc(&dk[i], 1/2)
@*/

func validateExpandedDK(spec paramSpec, dk []byte) bool {
	if !validDKLayout(spec, len(dk)) || len(dk) != spec.dkSize {
		return false
	}
	dkPKE := sliceRange(dk, 0, spec.dkPKELen)
	if !validatePolyVec12Canonical(spec.k, dkPKE) {
		return false
	}
	hOff := spec.dkPKELen + spec.pkSize
	ek := sliceRange(dk, spec.dkPKELen, hOff)
	if !validateEKCanonical(spec.k, ek) {
		return false
	}
	gotH /*@ @ @*/ := keccak.SumSHA3256(ek)
	var wantH /*@ @ @*/ [32]byte
	copy(wantH[:], sliceRange(dk, hOff, hOff+32) /*@, perm(1/2) @*/)
	return subtleext.Equal32(&gotH, &wantH) == 1
}

type cbdVecOpts struct {
	nonce uint8
	k     uint8
	eta   uint8
	doNTT bool
}

/*@
requires acc(sigma, 1/8) && acc(out) && 2 <= opts.k && opts.k <= maxK && (opts.eta == 2 || opts.eta == 3)
ensures  acc(sigma, 1/8) && acc(out)
ensures  forall i int, n int :: 0 <= i && i < int(opts.k) && 0 <= n && n < 256 ==> -1664 <= out[i][n] && out[i][n] <= 1664
@*/

func sampleCBDVec(sigma *[32]byte, opts cbdVecOpts, out *[maxK]poly) uint8 {
	k := int(opts.k)
	if k < 2 || k > maxK {
		return opts.nonce
	}
	nonce := opts.nonce
	//@ invariant 0 <= i && i <= k && acc(sigma, 1/8) && acc(out)
	//@ invariant forall r int, n int :: 0 <= r && r < i && 0 <= n && n < 256 ==> -1664 <= out[r][n] && out[r][n] <= 1664
	for i := 0; i < k; {
		out[i] = prfCBD(sigma, nonce, int(opts.eta))
		nonce++
		if opts.doNTT {
			kernels.MLKEMNTT((*[256]int16)(&out[i]))
		}
		i++
	}
	return nonce
}

/*@
requires 2 <= spec.k && spec.k <= maxK && acc(row, 1/4) && acc(s, 1/4) && acc(eRow, 1/4) && acc(out)
requires forall j int, n int :: 0 <= j && j < spec.k && 0 <= n && n < 256 ==> -3328 <= row[j][n] && row[j][n] <= 3328 && -3328 <= s[j][n] && s[j][n] <= 3328
requires forall n int :: 0 <= n && n < 256 ==> -1664 <= eRow[n] && eRow[n] <= 1664
ensures  acc(row, 1/4) && acc(s, 1/4) && acc(eRow, 1/4) && acc(out)
ensures  forall n int :: 0 <= n && n < 256 ==> -1664 <= out[n] && out[n] <= 1664
@*/

func (spec paramSpec) matRowDotAdd(row, s *[maxK]poly, eRow, out *poly) {
	k := spec.k
	if k < 2 || k > maxK {
		return
	}
	var sum /*@ @ @*/ poly
	//@ invariant 0 <= j && j <= k && acc(row, 1/4) && acc(s, 1/4) && acc(&sum)
	//@ invariant forall c int, n int :: 0 <= c && c < k && 0 <= n && n < 256 ==> -3328 <= row[c][n] && row[c][n] <= 3328 && -3328 <= s[c][n] && s[c][n] <= 3328
	//@ invariant forall n int :: 0 <= n && n < 256 ==> -1664 <= sum[n] && sum[n] <= 1664
	for j := 0; j < k; {
		kernels.MLKEMBaseMulAccum((*[256]int16)(&sum), (*[256]int16)(&row[j]), (*[256]int16)(&s[j]))
		j++
	}
	kernels.MLKEMToMont((*[256]int16)(&sum))
	polyAdd(out, &sum, eRow)
	clearPoly(&sum)
}

/*@
requires 2 <= spec.k && spec.k <= maxK && acc(matA, 1/2) && acc(s, 1/2) && acc(e, 1/2) && acc(tHat)
requires forall i int, j int, n int :: 0 <= i && i < spec.k && 0 <= j && j < spec.k && 0 <= n && n < 256 ==> -3328 <= matA[i][j][n] && matA[i][j][n] <= 3328
requires forall j int, n int :: 0 <= j && j < spec.k && 0 <= n && n < 256 ==> -3328 <= s[j][n] && s[j][n] <= 3328 && -1664 <= e[j][n] && e[j][n] <= 1664
ensures  acc(matA, 1/2) && acc(s, 1/2) && acc(e, 1/2) && acc(tHat)
ensures  forall i int, n int :: 0 <= i && i < spec.k && 0 <= n && n < 256 ==> -1664 <= tHat[i][n] && tHat[i][n] <= 1664
@*/

func (spec paramSpec) matVecMulKeyGen(matA *[maxK][maxK]poly, s, e, tHat *[maxK]poly) {
	k := spec.k
	if k < 2 || k > maxK {
		return
	}
	//@ invariant 0 <= i && i <= k && acc(matA, 1/2) && acc(s, 1/2) && acc(e, 1/2) && acc(tHat)
	//@ invariant forall r int, c int, n int :: 0 <= r && r < k && 0 <= c && c < k && 0 <= n && n < 256 ==> -3328 <= matA[r][c][n] && matA[r][c][n] <= 3328
	//@ invariant forall c int, n int :: 0 <= c && c < k && 0 <= n && n < 256 ==> -3328 <= s[c][n] && s[c][n] <= 3328 && -1664 <= e[c][n] && e[c][n] <= 1664
	//@ invariant forall r int, n int :: 0 <= r && r < i && 0 <= n && n < 256 ==> -1664 <= tHat[r][n] && tHat[r][n] <= 1664
	for i := 0; i < k; {
		spec.matRowDotAdd(&matA[i], s, &e[i], &tHat[i])
		i++
	}
}

/*@
requires (spec.k == 2 || spec.k == 3 || spec.k == 4) && (spec.eta1 == 2 || spec.eta1 == 3) && acc(d, 1/2)
requires len(ekOut) == 384*spec.k+32 && len(dkPKEOut) == 384*spec.k
requires forall i int :: 0 <= i && i < len(ekOut) ==> acc(&ekOut[i])
requires forall i int :: 0 <= i && i < len(dkPKEOut) ==> acc(&dkPKEOut[i])
ensures  acc(d, 1/2)
ensures  forall i int :: 0 <= i && i < len(ekOut) ==> acc(&ekOut[i])
ensures  forall i int :: 0 <= i && i < len(dkPKEOut) ==> acc(&dkPKEOut[i])
@*/

func kpkeKeyGen(spec paramSpec, d *[32]byte, ekOut, dkPKEOut []byte) {
	k := spec.k
	if k < 2 || k > maxK {
		return
	}
	var gIn /*@ @ @*/ [33]byte
	copy(gIn[:32], d[:] /*@, perm(1/2) @*/)
	gIn[32] = byte(k)
	gOut /*@ @ @*/ := keccak.SumSHA3512(gIn[:])
	var rho /*@ @ @*/ [32]byte
	var sigma /*@ @ @*/ [32]byte
	copy(rho[:], gOut[:32] /*@, perm(1/2) @*/)
	copy(sigma[:], gOut[32:] /*@, perm(1/2) @*/)

	var matA /*@ @ @*/ [maxK][maxK]poly
	sampleMatrixA(&rho, k, false, &matA)

	var s /*@ @ @*/ [maxK]poly
	var e /*@ @ @*/ [maxK]poly
	var tHat /*@ @ @*/ [maxK]poly
	nonce := sampleCBDVec(&sigma, cbdVecOpts{nonce: 0, k: uint8(k), eta: uint8(spec.eta1), doNTT: true}, &s) //nolint:gosec // k<=4, eta1<=3
	_ = sampleCBDVec(&sigma, cbdVecOpts{nonce: nonce, k: uint8(k), eta: uint8(spec.eta1), doNTT: true}, &e)  //nolint:gosec // k<=4, eta1<=3
	spec.matVecMulKeyGen(&matA, &s, &e, &tHat)

	encodePolyVec12(ekOut, &tHat, k)
	encodePolyVec12(dkPKEOut, &s, k)
	copy(sliceRange(ekOut, 384*k, 384*k+32), rho[:] /*@, perm(1/2) @*/)

	clearPolyVec(&s)
	clearPolyVec(&e)
	subtleext.ClearBytes(gIn[:])
	subtleext.ClearBytes(gOut[:])
	subtleext.Clear32(&sigma)
}

/*@
requires 2 <= k && k <= maxK && acc(a, 1/4) && acc(b, 1/4) && acc(out)
requires forall n int :: 0 <= n && n < 256 ==> -16383 <= out[n] && out[n] <= 16383
requires forall i int, n int :: 0 <= i && i < k && 0 <= n && n < 256 ==> -4095 <= a[i][n] && a[i][n] <= 4095 && -3328 <= b[i][n] && b[i][n] <= 3328
ensures  acc(a, 1/4) && acc(b, 1/4) && acc(out)
ensures  forall n int :: 0 <= n && n < 256 ==> -3328 <= out[n] && out[n] <= 3328
@*/

func innerProdINTT(a, b *[maxK]poly, k int, out *poly) {
	if k < 2 || k > maxK {
		return
	}
	//@ invariant 0 <= i && i <= k && acc(a, 1/4) && acc(b, 1/4) && acc(out)
	//@ invariant forall r int, n int :: 0 <= r && r < k && 0 <= n && n < 256 ==> -4095 <= a[r][n] && a[r][n] <= 4095 && -3328 <= b[r][n] && b[r][n] <= 3328
	//@ invariant forall n int :: 0 <= n && n < 256 ==> -16383 <= out[n] && out[n] <= 16383
	for i := 0; i < k; {
		kernels.MLKEMBaseMulAccum((*[256]int16)(out), (*[256]int16)(&a[i]), (*[256]int16)(&b[i]))
		i++
	}
	kernels.MLKEMINTT((*[256]int16)(out))
}

/*@
requires (spec.k == 2 || spec.k == 3 || spec.k == 4) && (spec.eta1 == 2 || spec.eta1 == 3)
requires (spec.du == 10 || spec.du == 11) && (spec.dv == 4 || spec.dv == 5)
requires len(ek) == 384*spec.k+32 && len(ctOut) == 32*spec.du*spec.k+32*spec.dv
requires acc(m, 1/4) && acc(r, 1/4)
requires forall i int :: 0 <= i && i < len(ek) ==> acc(&ek[i], 1/4)
requires forall i int :: 0 <= i && i < len(ctOut) ==> acc(&ctOut[i])
ensures  acc(m, 1/4) && acc(r, 1/4)
ensures  forall i int :: 0 <= i && i < len(ek) ==> acc(&ek[i], 1/4)
ensures  forall i int :: 0 <= i && i < len(ctOut) ==> acc(&ctOut[i])
@*/

func (spec paramSpec) kpkeEncrypt(ek []byte, m, r *[32]byte, ctOut []byte) {
	if !validPKESpec(spec) {
		return
	}
	k := spec.k
	uTotal := 32 * spec.du * k
	var tHat /*@ @ @*/ [maxK]poly
	var y /*@ @ @*/ [maxK]poly
	var e1 /*@ @ @*/ [maxK]poly
	decodePolyVec12(&tHat, ek, k)
	var rho /*@ @ @*/ [32]byte
	copy(rho[:], sliceRange(ek, 384*k, 384*k+32) /*@, perm(1/8) @*/)

	var matAT /*@ @ @*/ [maxK][maxK]poly
	sampleMatrixA(&rho, k, true, &matAT)

	nonce := sampleCBDVec(r, cbdVecOpts{nonce: 0, k: uint8(k), eta: uint8(spec.eta1), doNTT: true}, &y) //nolint:gosec // k<=4, eta1<=3
	nonce = sampleCBDVec(r, cbdVecOpts{nonce: nonce, k: uint8(k), eta: 2, doNTT: false}, &e1)           //nolint:gosec // k<=4
	e2 /*@ @ @*/ := prfCBD(r, nonce, 2)

	spec.encryptU(&matAT, &y, &e1, sliceRange(ctOut, 0, uTotal))

	var v /*@ @ @*/ poly
	var mu /*@ @ @*/ poly
	innerProdINTT(&tHat, &y, k, &v)
	decodeMsg(&mu, m)
	polyAddInPlace(&v, &e2)
	polyAddInPlace(&v, &mu)
	compressPolyV(sliceRange(ctOut, uTotal, len(ctOut)), &v, spec.dv)

	clearPolyVec(&y)
	clearPolyVec(&e1)
	clearPoly(&e2)
	clearPoly(&v)
	clearPoly(&mu)
}

/*@
requires validPKESpec(spec) && len(uOut) == 32*spec.du*spec.k
requires acc(matAT, 1/2) && acc(y, 1/2) && acc(e1, 1/2)
requires forall i int, j int, n int :: 0 <= i && i < spec.k && 0 <= j && j < spec.k && 0 <= n && n < 256 ==> -3328 <= matAT[i][j][n] && matAT[i][j][n] <= 3328
requires forall j int, n int :: 0 <= j && j < spec.k && 0 <= n && n < 256 ==> -3328 <= y[j][n] && y[j][n] <= 3328 && -1664 <= e1[j][n] && e1[j][n] <= 1664
requires forall idx int :: 0 <= idx && idx < len(uOut) ==> acc(&uOut[idx])
ensures  acc(matAT, 1/2) && acc(y, 1/2) && acc(e1, 1/2)
ensures  forall idx int :: 0 <= idx && idx < len(uOut) ==> acc(&uOut[idx])
@*/

func (spec paramSpec) encryptU(matAT *[maxK][maxK]poly, y, e1 *[maxK]poly, uOut []byte) {
	k := spec.k
	if !validPKESpec(spec) || k > maxK {
		return
	}
	uStride := 32 * spec.du
	var u /*@ @ @*/ poly
	//@ invariant 0 <= i && i <= k && acc(matAT, 1/2) && acc(y, 1/2) && acc(e1, 1/2) && acc(&u)
	//@ invariant forall r int, c int, n int :: 0 <= r && r < k && 0 <= c && c < k && 0 <= n && n < 256 ==> -3328 <= matAT[r][c][n] && matAT[r][c][n] <= 3328
	//@ invariant forall c int, n int :: 0 <= c && c < k && 0 <= n && n < 256 ==> -3328 <= y[c][n] && y[c][n] <= 3328 && -1664 <= e1[c][n] && e1[c][n] <= 1664
	//@ invariant forall idx int :: 0 <= idx && idx < len(uOut) ==> acc(&uOut[idx])
	for i := 0; i < k; {
		u = poly{}
		innerProdINTT(&matAT[i], y, k, &u)
		polyAddInPlace(&u, &e1[i])
		compressPolyU(sliceRange(uOut, uStride*i, uStride*i+uStride), &u, spec.du)
		i++
	}
	clearPoly(&u)
}

/*@
requires (spec.k == 2 || spec.k == 3 || spec.k == 4) && (spec.du == 10 || spec.du == 11) && (spec.dv == 4 || spec.dv == 5)
requires len(dkPKE) == 384*spec.k && len(ct) == 32*spec.du*spec.k+32*spec.dv && acc(mOut)
requires forall i int :: 0 <= i && i < len(dkPKE) ==> acc(&dkPKE[i], 1/4)
requires forall i int :: 0 <= i && i < len(ct) ==> acc(&ct[i], 1/4)
ensures  acc(mOut)
ensures  forall i int :: 0 <= i && i < len(dkPKE) ==> acc(&dkPKE[i], 1/4)
ensures  forall i int :: 0 <= i && i < len(ct) ==> acc(&ct[i], 1/4)
@*/

func kpkeDecrypt(spec paramSpec, dkPKE, ct []byte, mOut *[32]byte) {
	k := spec.k
	if !validPKESpec(spec) || k > maxK {
		return
	}
	uStride := 32 * spec.du
	var sHat /*@ @ @*/ [maxK]poly
	var u /*@ @ @*/ [maxK]poly
	decodePolyVec12(&sHat, dkPKE, k)
	//@ invariant 0 <= i && i <= k && acc(&sHat) && acc(&u)
	//@ invariant forall idx int :: 0 <= idx && idx < len(ct) ==> acc(&ct[idx], 1/4)
	//@ invariant forall r int, n int :: 0 <= r && r < k && 0 <= n && n < 256 ==> 0 <= sHat[r][n] && sHat[r][n] < 4096
	//@ invariant forall r int, n int :: 0 <= r && r < i && 0 <= n && n < 256 ==> -1664 <= u[r][n] && u[r][n] <= 1664
	for i := 0; i < k; {
		decompressPolyU(&u[i], sliceRange(ct, uStride*i, uStride*i+uStride), spec.du)
		kernels.MLKEMNTT((*[256]int16)(&u[i]))
		i++
	}
	var v /*@ @ @*/ poly
	var w /*@ @ @*/ poly
	decompressPolyV(&v, sliceRange(ct, uStride*k, len(ct)), spec.dv)
	innerProdINTT(&sHat, &u, k, &w)
	polySubFromInPlace(&w, &v)
	encodeMsg(mOut, &w)

	clearPolyVec(&sHat)
	clearPolyVec(&u)
	clearPoly(&v)
	clearPoly(&w)
}

/*@
requires acc(seed, 1/2)
requires forall i int :: 0 <= i && i < len(ekOut) ==> acc(&ekOut[i])
requires forall i int :: 0 <= i && i < len(dkOut) ==> acc(&dkOut[i])
ensures  acc(seed, 1/2)
ensures  forall i int :: 0 <= i && i < len(ekOut) ==> acc(&ekOut[i])
ensures  forall i int :: 0 <= i && i < len(dkOut) ==> acc(&dkOut[i])
@*/

func keyGenInternal(spec paramSpec, seed *[SeedSize]byte, ekOut, dkOut []byte) {
	if !validKeyGenInputs(spec, len(ekOut), len(dkOut)) {
		return
	}
	hOff := spec.dkPKELen + spec.pkSize
	var d /*@ @ @*/ [32]byte
	//@ invariant 0 <= idx && idx <= 32 && acc(&d) && acc(seed, 1/2)
	for idx := 0; idx < 32; {
		d[idx] = seed[idx]
		idx++
	}
	kpkeKeyGen(spec, &d, ekOut, sliceRange(dkOut, 0, spec.dkPKELen))
	copy(sliceRange(dkOut, spec.dkPKELen, hOff), ekOut /*@, perm(1/4) @*/)
	h /*@ @ @*/ := keccak.SumSHA3256(ekOut)
	copy(sliceRange(dkOut, hOff, hOff+32), h[:] /*@, perm(1/4) @*/)
	var z /*@ @ @*/ [32]byte
	//@ invariant 0 <= idx && idx <= 32 && acc(&z) && acc(seed, 1/2)
	for idx := 0; idx < 32; {
		z[idx] = seed[32+idx]
		idx++
	}
	copy(sliceRange(dkOut, hOff+32, hOff+64), z[:] /*@, perm(1/4) @*/)
	subtleext.Clear32(&d)
	subtleext.Clear32(&z)
}

/*@
requires acc(m, 1/2) && acc(ssOut) && acc(rOut)
requires forall i int :: 0 <= i && i < len(ek) ==> acc(&ek[i], 1/2)
ensures  acc(m, 1/2) && acc(ssOut) && acc(rOut)
ensures  forall i int :: 0 <= i && i < len(ek) ==> acc(&ek[i], 1/2)
@*/

func deriveEncapsCoins(ek []byte, m *[32]byte, ssOut *[SharedKeySize]byte, rOut *[32]byte) {
	h /*@ @ @*/ := keccak.SumSHA3256(ek)
	var gIn /*@ @ @*/ [64]byte
	copy(gIn[:32], m[:] /*@, perm(1/2) @*/)
	copy(gIn[32:], h[:] /*@, perm(1/2) @*/)
	gOut /*@ @ @*/ := keccak.SumSHA3512(gIn[:])
	copy(ssOut[:], gOut[:32] /*@, perm(1/2) @*/)
	copy(rOut[:], gOut[32:] /*@, perm(1/2) @*/)
	subtleext.ClearBytes(gIn[:])
	subtleext.ClearBytes(gOut[:])
}

/*@
requires acc(m, 1/2) && acc(ssOut)
requires forall i int :: 0 <= i && i < len(ek) ==> acc(&ek[i], 1/2)
requires forall i int :: 0 <= i && i < len(ctOut) ==> acc(&ctOut[i])
ensures  acc(m, 1/2) && acc(ssOut)
ensures  forall i int :: 0 <= i && i < len(ek) ==> acc(&ek[i], 1/2)
ensures  forall i int :: 0 <= i && i < len(ctOut) ==> acc(&ctOut[i])
@*/

func (spec paramSpec) encapsInternal(ek []byte, m *[32]byte, ssOut *[SharedKeySize]byte, ctOut []byte) {
	if !validEncapsInputs(spec, len(ek), len(ctOut)) {
		return
	}
	var r /*@ @ @*/ [32]byte
	deriveEncapsCoins(ek, m, ssOut, &r)
	spec.kpkeEncrypt(ek, m, &r, ctOut)
	subtleext.Clear32(&r)
}

/*@
requires forall i int :: 0 <= i && i < len(a) ==> acc(&a[i], 1/4)
requires forall i int :: 0 <= i && i < len(b) ==> acc(&b[i], 1/4)
ensures  forall i int :: 0 <= i && i < len(a) ==> acc(&a[i], 1/4)
ensures  forall i int :: 0 <= i && i < len(b) ==> acc(&b[i], 1/4)
@*/

func ctDiffBytes(a, b []byte) uint8 {
	if len(a) != len(b) {
		return 1
	}
	var diff byte
	//@ invariant 0 <= i && i <= len(a) && len(a) == len(b)
	//@ invariant forall k int :: 0 <= k && k < len(a) ==> acc(&a[k], 1/4)
	//@ invariant forall k int :: 0 <= k && k < len(b) ==> acc(&b[k], 1/4)
	for i := 0; i < len(a) && i < len(b); {
		diff |= a[i] ^ b[i]
		i++
	}
	return uint8(diff)
}

type decapsSeeds struct {
	m      [32]byte
	kPrime [32]byte
	rPrime [32]byte
}

/*@
requires validDKLayout(spec, len(dk)) && validPKESpec(spec) && (spec.eta1 == 2 || spec.eta1 == 3)
requires spec.ctSize == 32*spec.du*spec.k+32*spec.dv && spec.ctSize <= MLKEM1024CiphertextSize
requires len(dk) == spec.dkSize && len(ct) == spec.ctSize && acc(out)
requires forall i int :: 0 <= i && i < len(dk) ==> acc(&dk[i], 1/4)
requires forall i int :: 0 <= i && i < len(ct) ==> acc(&ct[i], 1/4)
ensures  acc(out)
ensures  forall i int :: 0 <= i && i < len(dk) ==> acc(&dk[i], 1/4)
ensures  forall i int :: 0 <= i && i < len(ct) ==> acc(&ct[i], 1/4)
@*/

func (spec paramSpec) decapsRecover(dk, ct []byte, out *decapsSeeds) {
	if !validDKLayout(spec, len(dk)) || len(ct) != spec.ctSize {
		return
	}
	hOff := spec.dkPKELen + spec.pkSize
	kpkeDecrypt(spec, sliceRange(dk, 0, spec.dkPKELen), ct, &out.m)

	var gIn /*@ @ @*/ [64]byte
	copy(gIn[:32], out.m[:] /*@, perm(1/4) @*/)
	copy(gIn[32:], sliceRange(dk, hOff, hOff+32) /*@, perm(1/8) @*/)
	gOut /*@ @ @*/ := keccak.SumSHA3512(gIn[:])
	copy(out.kPrime[:], gOut[:32] /*@, perm(1/4) @*/)
	copy(out.rPrime[:], gOut[32:] /*@, perm(1/4) @*/)
	subtleext.ClearBytes(gIn[:])
	subtleext.ClearBytes(gOut[:])
}

/*@
requires acc(ssOut) && acc(kBar, 1/4) && acc(kPrime, 1/8)
ensures  acc(ssOut) && acc(kBar, 1/4) && acc(kPrime, 1/8)
@*/

func foSelectKey32(ssOut, kBar, kPrime *[SharedKeySize]byte, diff uint8) {
	eq := subtleext.IsZeroU8(diff)
	copy(ssOut[:], kBar[:] /*@, perm(1/4) @*/)
	subtleext.Copy32(eq, ssOut, kPrime)
}

/*@
requires acc(ssOut)
requires forall i int :: 0 <= i && i < len(dk) ==> acc(&dk[i], 1/2)
requires forall i int :: 0 <= i && i < len(ct) ==> acc(&ct[i], 1/2)
ensures  acc(ssOut)
ensures  forall i int :: 0 <= i && i < len(dk) ==> acc(&dk[i], 1/2)
ensures  forall i int :: 0 <= i && i < len(ct) ==> acc(&ct[i], 1/2)
@*/

func decapsInternal(spec paramSpec, dk, ct []byte, ssOut *[SharedKeySize]byte) {
	if !validDecapsInputs(spec, len(dk), len(ct)) {
		return
	}
	hOff := spec.dkPKELen + spec.pkSize

	var seeds /*@ @ @*/ decapsSeeds
	spec.decapsRecover(dk, ct, &seeds)

	var kBar /*@ @ @*/ [32]byte
	jXof /*@ @ @*/ := keccak.NewSHAKE256()
	jXof.Write(sliceRange(dk, hOff+32, len(dk)))
	jXof.Write(ct)
	jXof.Read(kBar[:])
	jXof.Zeroize()

	var ctPrimeBuf /*@ @ @*/ [MLKEM1024CiphertextSize]byte
	ctPrime := sliceRange(ctPrimeBuf[:], 0, spec.ctSize)
	spec.kpkeEncrypt(sliceRange(dk, spec.dkPKELen, hOff), &seeds.m, &seeds.rPrime, ctPrime)

	foSelectKey32(ssOut, &kBar, &seeds.kPrime, ctDiffBytes(ct, ctPrime))
	subtleext.Clear32(&seeds.m)
	subtleext.Clear32(&seeds.kPrime)
	subtleext.Clear32(&seeds.rPrime)
	subtleext.Clear32(&kBar)
	subtleext.ClearBytes(ctPrimeBuf[:])
}
