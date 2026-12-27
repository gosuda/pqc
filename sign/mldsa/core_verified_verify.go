package mldsa

import (
	"gosuda.org/pqc/internal/keccak"
	"gosuda.org/pqc/internal/kernels"
)

// Layer 1 Gobra-subset cleanroom FIPS 204 verification pipeline:
// parameter/length validation, signature unpacking and z infinity-norm checks,
// w'Approx = A*z - c*t1*2^d reconstruction, UseHint -> w1' packing,
// message representative (pure, ExternalMu, HashML-DSA) hashing, and
// constant-time cTilde comparison.

/*@
pure
decreases
@*/

func validVerifyDims(spec paramSpec) bool {
	return (spec.k == 4 || spec.k == 6 || spec.k == 8) &&
		(spec.l == 4 || spec.l == 5 || spec.l == 7)
}

/*@
pure
decreases
@*/

func validVerifyGammas(spec paramSpec) bool {
	return ((spec.gamma1 == 131072 && spec.polyZBytes == 576) || (spec.gamma1 == 524288 && spec.polyZBytes == 640)) &&
		((spec.gamma2 == 95232 && spec.polyW1Bytes == 192) || (spec.gamma2 == 261888 && spec.polyW1Bytes == 128))
}

/*@
pure
decreases
@*/

func validVerifyBounds(spec paramSpec) bool {
	return 0 <= spec.beta && spec.beta < spec.gamma1 &&
		0 <= spec.omega && spec.omega <= 128 &&
		0 <= spec.ctildeBytes && spec.ctildeBytes <= 64 &&
		0 <= spec.tau && spec.tau <= 256
}

/*@
pure
decreases
@*/

func validVerifySpec(spec paramSpec) bool {
	return validVerifyDims(spec) &&
		validVerifyGammas(spec) &&
		validVerifyBounds(spec) &&
		spec.pkSize == 32+spec.k*polyT1Bytes &&
		spec.sigSize == spec.ctildeBytes+spec.l*spec.polyZBytes+spec.omega+spec.k
}

// verifyPolyInfNorm checks whether every coefficient of public signature polynomial p
// strictly satisfies -bound < p[n] < bound.
/*@
requires acc(p, 1/16) && 0 < bound && bound < 8380417
ensures  acc(p, 1/16)
ensures  ok ==> forall n int :: 0 <= n && n < 256 ==> -bound < p[n] && p[n] < bound
ensures  !ok ==> exists n int :: 0 <= n && n < 256 && (p[n] <= -bound || p[n] >= bound)
@*/

func verifyPolyInfNorm(p *poly, bound int32) (ok bool) {
	//@ invariant 0 <= i && i <= 256 && acc(p, 1/16)
	//@ invariant forall k int :: 0 <= k && k < i ==> -bound < p[k] && p[k] < bound
	for i := 0; i < 256; {
		x := p[i]
		if x <= -bound || x >= bound {
			return false
		}
		i++
	}
	return true
}

type w1RecomputeArgs struct {
	spec    paramSpec
	pkBytes []byte
	c       *poly
	z       *[maxL]poly
	hints   *[maxK][256]uint8
}

/*@
requires acc(row)
ensures  acc(row) && forall n int :: 0 <= n && n < 256 ==> row[n] == 0
@*/

func zeroHintRow(row *[256]uint8) {
	//@ invariant 0 <= n && n <= 256 && acc(row)
	//@ invariant forall m int :: 0 <= m && m < n ==> row[m] == 0
	for n := 0; n < 256; {
		row[n] = 0
		n++
	}
}

/*@
requires acc(h)
ensures  acc(h)
ensures  forall i int, n int :: 0 <= i && i < maxK && 0 <= n && n < 256 ==> h[i][n] == 0
@*/

func zeroHints(h *[maxK][256]uint8) {
	//@ invariant 0 <= i && i <= maxK && acc(h)
	//@ invariant forall r int, n int :: 0 <= r && r < i && 0 <= n && n < 256 ==> h[r][n] == 0
	for i := 0; i < maxK; {
		zeroHintRow(&h[i])
		i++
	}
}

/*@
requires validVerifySpec(spec) && len(sig) == spec.sigSize
requires acc(z) && acc(hints) && forall i int :: 0 <= i && i < len(sig) ==> acc(&sig[i], 1/4)
ensures  acc(z) && acc(hints) && forall i int :: 0 <= i && i < len(sig) ==> acc(&sig[i], 1/4)
ensures  ok ==> forall j int, n int :: 0 <= j && j < spec.l && 0 <= n && n < 256 ==> -75423753 <= z[j][n] && z[j][n] <= 75423753
ensures  ok ==> forall i int, n int :: 0 <= i && i < spec.k && 0 <= n && n < 256 ==> 0 <= hints[i][n] && hints[i][n] <= 1
@*/

func decodeSigForVerify(spec paramSpec, sig []byte, z *[maxL]poly, hints *[maxK][256]uint8) (ok bool) {
	l := spec.l
	if !validVerifySpec(spec) || len(sig) != spec.sigSize || l > maxL {
		return false
	}
	//@ invariant 0 <= j && j <= l && acc(z) && forall idx int :: 0 <= idx && idx < len(sig) ==> acc(&sig[idx], 1/4)
	//@ invariant forall r int, n int :: 0 <= r && r < j && 0 <= n && n < 256 ==> -75423753 <= z[r][n] && z[r][n] <= 75423753
	for j := 0; j < l; {
		off := spec.ctildeBytes + j*spec.polyZBytes
		zSlice := sliceRange(sig, off, off+spec.polyZBytes)
		if len(zSlice) != spec.polyZBytes {
			return false
		}
		unpackZ(&z[j], zSlice, spec.gamma1)
		if !verifyPolyInfNorm(&z[j], spec.gamma1-spec.beta) {
			return false
		}
		kernels.MLDSANTT((*[256]int32)(&z[j]))
		j++
	}
	zeroHints(hints)
	hintOff := spec.ctildeBytes + l*spec.polyZBytes
	return unpackHints(hints, sliceRange(sig, hintOff, len(sig)), spec.k, spec.omega)
}

/*@
requires acc(t1) && forall m int :: 0 <= m && m < 256 ==> 0 <= t1[m] && t1[m] < 1024
ensures  acc(t1) && forall m int :: 0 <= m && m < 256 ==> -75423753 <= t1[m] && t1[m] <= 75423753
@*/

func scaleAndNTTPolyT1(t1 *poly) {
	//@ invariant 0 <= n && n <= 256 && acc(t1)
	//@ invariant forall m int :: 0 <= m && m < n ==> 0 <= t1[m] && t1[m] < 8380417
	//@ invariant forall m int :: n <= m && m < 256 ==> 0 <= t1[m] && t1[m] < 1024
	for n := 0; n < 256; {
		t1[n] *= 8192
		n++
	}
	kernels.MLDSANTT((*[256]int32)(t1))
}

/*@
requires acc(az) && acc(ct1, 1/8)
requires forall m int :: 0 <= m && m < 256 ==> -58662919 <= az[m] && az[m] <= 58662919
requires forall m int :: 0 <= m && m < 256 ==> -8380417 < ct1[m] && ct1[m] < 8380417
ensures  acc(az) && acc(ct1, 1/8)
ensures  forall m int :: 0 <= m && m < 256 ==> -8380417 < az[m] && az[m] < 8380417
@*/

func subAndINTTWApprox(az, ct1 *poly) {
	//@ invariant 0 <= n && n <= 256 && acc(az) && acc(ct1, 1/8)
	//@ invariant forall m int :: 0 <= m && m < n ==> -6283009 <= az[m] && az[m] <= 6283008
	//@ invariant forall m int :: n <= m && m < 256 ==> -58662919 <= az[m] && az[m] <= 58662919
	//@ invariant forall m int :: 0 <= m && m < 256 ==> -8380417 < ct1[m] && ct1[m] < 8380417
	for n := 0; n < 256; {
		az[n] = kernels.MLDSAReduce32(az[n] - ct1[n])
		n++
	}
	kernels.MLDSAINTT((*[256]int32)(az))
}

/*@
requires acc(w1Out) && acc(wApprox, 1/8) && acc(hintRow, 1/8) && (gamma2 == 95232 || gamma2 == 261888)
requires forall m int :: 0 <= m && m < 256 ==> -8380417 < wApprox[m] && wApprox[m] < 8380417 && 0 <= hintRow[m] && hintRow[m] <= 1
ensures  acc(w1Out) && acc(wApprox, 1/8) && acc(hintRow, 1/8)
ensures  gamma2 == 95232 ==> forall m int :: 0 <= m && m < 256 ==> 0 <= w1Out[m] && w1Out[m] < 44
ensures  gamma2 == 261888 ==> forall m int :: 0 <= m && m < 256 ==> 0 <= w1Out[m] && w1Out[m] < 16
@*/

func applyHintsRow(w1Out *[256]uint32, wApprox *poly, hintRow *[256]uint8, gamma2 int32) {
	//@ invariant 0 <= n && n <= 256 && acc(w1Out) && acc(wApprox, 1/8) && acc(hintRow, 1/8)
	//@ invariant forall m int :: 0 <= m && m < 256 ==> -8380417 < wApprox[m] && wApprox[m] < 8380417 && 0 <= hintRow[m] && hintRow[m] <= 1
	//@ invariant gamma2 == 95232 ==> forall m int :: 0 <= m && m < n ==> 0 <= w1Out[m] && w1Out[m] < 44
	//@ invariant gamma2 == 261888 ==> forall m int :: 0 <= m && m < n ==> 0 <= w1Out[m] && w1Out[m] < 16
	for n := 0; n < 256; {
		w1Out[n] = useHintCoeff(hintRow[n], kernels.MLDSAFreeze(wApprox[n]), gamma2)
		n++
	}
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
	scaleAndNTTPolyT1(&t1)
	kernels.MLDSAPointwiseMontAccum((*[256]int32)(&ct1), (*[256]int32)(args.c), (*[256]int32)(&t1))
	subAndINTTWApprox(&az, &ct1)
	var w1 /*@ @ @*/ [256]uint32
	applyHintsRow(&w1, &az, &args.hints[i], spec.gamma2)
	packW1(sliceRange(out, i*spec.polyW1Bytes, (i+1)*spec.polyW1Bytes), &w1, spec.gamma2)
}

/*@
requires acc(args.c, 1/2) && acc(args.z, 1/2) && acc(args.hints, 1/2)
requires validVerifySpec(args.spec)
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
	if !validVerifySpec(spec) || len(pkBytes) < 32 || len(pkBytes) != spec.pkSize || len(out) != spec.k*spec.polyW1Bytes {
		return
	}
	var rho /*@ @ @*/ [32]byte
	//@ invariant 0 <= idx && idx <= 32 && acc(&rho) && len(pkBytes) >= 32 && len(pkBytes) == spec.pkSize
	//@ invariant forall k int :: 0 <= k && k < len(pkBytes) ==> acc(&pkBytes[k], 1/2)
	for idx := 0; idx < 32; {
		rho[idx] = pkBytes[idx]
		idx++
	}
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
requires acc(mu, 1/4) && 0 <= ctildeBytes && ctildeBytes <= 64 && len(ctilde) == ctildeBytes
requires forall i int :: 0 <= i && i < len(w1Slice) ==> acc(&w1Slice[i], 1/4)
requires forall i int :: 0 <= i && i < len(ctilde) ==> acc(&ctilde[i], 1/8)
ensures  acc(mu, 1/4)
ensures  forall i int :: 0 <= i && i < len(w1Slice) ==> acc(&w1Slice[i], 1/4)
ensures  forall i int :: 0 <= i && i < len(ctilde) ==> acc(&ctilde[i], 1/8)
@*/

func verifyCTildeMatch(mu *[MuSize]byte, w1Slice, ctilde []byte, ctildeBytes int) (ok bool) {
	if ctildeBytes < 0 || ctildeBytes > 64 || len(ctilde) != ctildeBytes {
		return false
	}
	var gotCtilde /*@ @ @*/ [64]byte
	gotSlice := sliceRange(gotCtilde[:], 0, ctildeBytes)
	xof /*@ @ @*/ := keccak.NewSHAKE256()
	xof.Write(mu[:])
	xof.Write(w1Slice)
	xof.Read(gotSlice)
	xof.Zeroize()
	return ctEqualBytes(gotSlice, ctilde)
}

/*@
requires acc(mu, 1/2)
requires forall i int :: 0 <= i && i < len(pkBytes) ==> acc(&pkBytes[i], 1/2)
requires forall i int :: 0 <= i && i < len(sig) ==> acc(&sig[i], 1/2)
ensures  acc(mu, 1/2)
ensures  forall i int :: 0 <= i && i < len(pkBytes) ==> acc(&pkBytes[i], 1/2)
ensures  forall i int :: 0 <= i && i < len(sig) ==> acc(&sig[i], 1/2)
ensures  ok ==> validVerifySpec(spec) && len(pkBytes) == spec.pkSize && len(sig) == spec.sigSize
@*/

func verifyMuInternal(spec paramSpec, pkBytes []byte, mu *[MuSize]byte, sig []byte) (ok bool) {
	if !validVerifySpec(spec) || len(pkBytes) != spec.pkSize || len(sig) != spec.sigSize {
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
	return verifyCTildeMatch(mu, w1Slice, ctilde, spec.ctildeBytes)
}

/*@
requires forall i int :: 0 <= i && i < len(pkBytes) ==> acc(&pkBytes[i], 1/2)
requires forall i int :: 0 <= i && i < len(muBytes) ==> acc(&muBytes[i], 1/2)
requires forall i int :: 0 <= i && i < len(sig) ==> acc(&sig[i], 1/2)
ensures  forall i int :: 0 <= i && i < len(pkBytes) ==> acc(&pkBytes[i], 1/2)
ensures  forall i int :: 0 <= i && i < len(muBytes) ==> acc(&muBytes[i], 1/2)
ensures  forall i int :: 0 <= i && i < len(sig) ==> acc(&sig[i], 1/2)
ensures  ok ==> len(muBytes) == MuSize && validVerifySpec(spec) && len(pkBytes) == spec.pkSize && len(sig) == spec.sigSize
@*/

func verifyExternalMuInternal(spec paramSpec, pkBytes, muBytes, sig []byte) (ok bool) {
	if len(muBytes) != MuSize {
		return false
	}
	var mu /*@ @ @*/ [MuSize]byte
	//@ invariant 0 <= idx && idx <= MuSize && acc(&mu) && len(muBytes) == MuSize
	//@ invariant forall i int :: 0 <= i && i < len(muBytes) ==> acc(&muBytes[i], 1/2)
	for idx := 0; idx < MuSize; {
		mu[idx] = muBytes[idx]
		idx++
	}
	return verifyMuInternal(spec, pkBytes, &mu, sig)
}

/*@
requires acc(tr, 1/2) && len(ctx) <= 255
requires forall i int :: 0 <= i && i < len(ctx) ==> acc(&ctx[i], 1/2)
requires forall i int :: 0 <= i && i < len(msg) ==> acc(&msg[i], 1/2)
ensures  acc(tr, 1/2)
ensures  forall i int :: 0 <= i && i < len(ctx) ==> acc(&ctx[i], 1/2)
ensures  forall i int :: 0 <= i && i < len(msg) ==> acc(&msg[i], 1/2)
@*/

func computePureMu(tr *[64]byte, ctx, msg []byte) [MuSize]byte {
	var mu /*@ @ @*/ [MuSize]byte
	xof /*@ @ @*/ := keccak.NewSHAKE256()
	xof.Write(tr[:])
	var hdr /*@ @ @*/ [2]byte
	hdr[0] = 0x00
	hdr[1] = byte(len(ctx)) //nolint:gosec // validated <= 255
	xof.Write(hdr[:])
	xof.Write(ctx)
	xof.Write(msg)
	xof.Read(mu[:])
	xof.Zeroize()
	return mu
}

/*@
requires acc(tr, 1/2) && acc(oid, 1/2) && len(ctx) <= 255
requires forall i int :: 0 <= i && i < len(ctx) ==> acc(&ctx[i], 1/2)
requires forall i int :: 0 <= i && i < len(digest) ==> acc(&digest[i], 1/2)
ensures  acc(tr, 1/2) && acc(oid, 1/2)
ensures  forall i int :: 0 <= i && i < len(ctx) ==> acc(&ctx[i], 1/2)
ensures  forall i int :: 0 <= i && i < len(digest) ==> acc(&digest[i], 1/2)
@*/

func computeHashMu(tr *[64]byte, ctx []byte, oid *[11]byte, digest []byte) [MuSize]byte {
	var mu /*@ @ @*/ [MuSize]byte
	xof /*@ @ @*/ := keccak.NewSHAKE256()
	xof.Write(tr[:])
	var hdr /*@ @ @*/ [2]byte
	hdr[0] = 0x01
	hdr[1] = byte(len(ctx)) //nolint:gosec // validated <= 255
	xof.Write(hdr[:])
	xof.Write(ctx)
	xof.Write(oid[:])
	xof.Write(digest)
	xof.Read(mu[:])
	xof.Zeroize()
	return mu
}

type pureVerifyArgs struct {
	spec    paramSpec
	pkBytes []byte
	tr      *[64]byte
	ctx     []byte
	msg     []byte
	sig     []byte
}

type hashVerifyArgs struct {
	spec    paramSpec
	pkBytes []byte
	tr      *[64]byte
	ctx     []byte
	oid     *[11]byte
	digest  []byte
	sig     []byte
}

/*@
requires acc(args.tr, 1/2)
requires forall i int :: 0 <= i && i < len(args.pkBytes) ==> acc(&args.pkBytes[i], 1/2)
requires forall i int :: 0 <= i && i < len(args.ctx) ==> acc(&args.ctx[i], 1/2)
requires forall i int :: 0 <= i && i < len(args.msg) ==> acc(&args.msg[i], 1/2)
requires forall i int :: 0 <= i && i < len(args.sig) ==> acc(&args.sig[i], 1/2)
ensures  acc(args.tr, 1/2)
ensures  forall i int :: 0 <= i && i < len(args.pkBytes) ==> acc(&args.pkBytes[i], 1/2)
ensures  forall i int :: 0 <= i && i < len(args.ctx) ==> acc(&args.ctx[i], 1/2)
ensures  forall i int :: 0 <= i && i < len(args.msg) ==> acc(&args.msg[i], 1/2)
ensures  forall i int :: 0 <= i && i < len(args.sig) ==> acc(&args.sig[i], 1/2)
ensures  ok ==> len(args.ctx) <= 255 && validVerifySpec(args.spec) && len(args.pkBytes) == args.spec.pkSize && len(args.sig) == args.spec.sigSize
@*/

func verifyPureInternal(args pureVerifyArgs) (ok bool) {
	if len(args.ctx) > 255 || !validVerifySpec(args.spec) || len(args.pkBytes) != args.spec.pkSize || len(args.sig) != args.spec.sigSize {
		return false
	}
	mu /*@ @ @*/ := computePureMu(args.tr, args.ctx, args.msg)
	return verifyMuInternal(args.spec, args.pkBytes, &mu, args.sig)
}

/*@
requires acc(args.tr, 1/2) && acc(args.oid, 1/2)
requires forall i int :: 0 <= i && i < len(args.pkBytes) ==> acc(&args.pkBytes[i], 1/2)
requires forall i int :: 0 <= i && i < len(args.ctx) ==> acc(&args.ctx[i], 1/2)
requires forall i int :: 0 <= i && i < len(args.digest) ==> acc(&args.digest[i], 1/2)
requires forall i int :: 0 <= i && i < len(args.sig) ==> acc(&args.sig[i], 1/2)
ensures  acc(args.tr, 1/2) && acc(args.oid, 1/2)
ensures  forall i int :: 0 <= i && i < len(args.pkBytes) ==> acc(&args.pkBytes[i], 1/2)
ensures  forall i int :: 0 <= i && i < len(args.ctx) ==> acc(&args.ctx[i], 1/2)
ensures  forall i int :: 0 <= i && i < len(args.digest) ==> acc(&args.digest[i], 1/2)
ensures  forall i int :: 0 <= i && i < len(args.sig) ==> acc(&args.sig[i], 1/2)
ensures  ok ==> len(args.ctx) <= 255 && validVerifySpec(args.spec) && len(args.pkBytes) == args.spec.pkSize && len(args.sig) == args.spec.sigSize
@*/

func verifyHashInternal(args hashVerifyArgs) (ok bool) {
	if len(args.ctx) > 255 || !validVerifySpec(args.spec) || len(args.pkBytes) != args.spec.pkSize || len(args.sig) != args.spec.sigSize {
		return false
	}
	mu /*@ @ @*/ := computeHashMu(args.tr, args.ctx, args.oid, args.digest)
	return verifyMuInternal(args.spec, args.pkBytes, &mu, args.sig)
}
