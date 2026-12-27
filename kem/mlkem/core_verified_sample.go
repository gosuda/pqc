package mlkem

import (
	"gosuda.org/pqc/internal/keccak"
	"gosuda.org/pqc/internal/subtleext"
)

// Layer 1 Gobra-subset cleanroom FIPS 203 sampling: SHAKE128 NTT rejection
// sampling (1x and 4x batched) and SHAKE256 centered binomial distribution
// (CBD2/CBD3) noise samplers with proved coefficient bounds.

/*@
requires acc(out) && 0 <= startJ && startJ <= 256
requires forall n int :: 0 <= n && n < startJ ==> 0 <= out[n] && out[n] < 3329
ensures  acc(out) && startJ <= nextJ && nextJ <= 256
ensures  forall n int :: 0 <= n && n < nextJ ==> 0 <= out[n] && out[n] < 3329
@*/

func acceptNTTCoeff(out *poly, startJ int, d int16) (nextJ int) {
	if d >= 0 && d < 3329 && startJ >= 0 && startJ < 256 {
		out[startJ] = d
		return startJ + 1
	}
	return startJ
}

/*@
requires acc(out) && 0 <= startJ && startJ <= 256 && len(buf) == keccak.RateSHAKE128
requires forall k int :: 0 <= k && k < len(buf) ==> acc(&buf[k], 1/8)
requires forall n int :: 0 <= n && n < startJ ==> 0 <= out[n] && out[n] < 3329
ensures  acc(out) && startJ <= nextJ && nextJ <= 256
ensures  forall k int :: 0 <= k && k < len(buf) ==> acc(&buf[k], 1/8)
ensures  forall n int :: 0 <= n && n < nextJ ==> 0 <= out[n] && out[n] < 3329
@*/

func parseNTTBlock(out *poly, startJ int, buf []byte) (nextJ int) {
	if len(buf) < keccak.RateSHAKE128 || startJ < 0 || startJ >= 256 {
		return startJ
	}
	j := startJ
	//@ invariant 0 <= blk && blk <= 56 && startJ <= j && j <= 256 && acc(out)
	//@ invariant forall k int :: 0 <= k && k < len(buf) ==> acc(&buf[k], 1/8)
	//@ invariant forall n int :: 0 <= n && n < j ==> 0 <= out[n] && out[n] < 3329
	for blk := 0; blk < 56 && j < 256; {
		off := 3 * blk
		b0, b1, b2 := uint16(buf[off]), uint16(buf[off+1]), uint16(buf[off+2])
		d1 := int16(b0 | ((b1 & 0x0F) << 8)) //nolint:gosec // 12-bit value < 4096
		d2 := int16((b1 >> 4) | (b2 << 4))   //nolint:gosec // 12-bit value < 4096
		j = acceptNTTCoeff(out, j, d1)
		j = acceptNTTCoeff(out, j, d2)
		blk++
	}
	return j
}

/*@
requires acc(dst) && acc(rho, 1/16)
ensures  acc(dst) && acc(rho, 1/16)
@*/

func initNTTSeed(dst *[34]byte, rho *[32]byte, col, row uint8) {
	//@ invariant 0 <= idx && idx <= 32 && acc(dst) && acc(rho, 1/16)
	for idx := 0; idx < 32; {
		dst[idx] = rho[idx]
		idx++
	}
	dst[32] = byte(col)
	dst[33] = byte(row)
}

/*@
requires acc(rho, 1/8)
ensures  acc(rho, 1/8)
ensures  forall n int :: 0 <= n && n < 256 ==> 0 <= res[n] && res[n] < 3329
@*/

func sampleNTT(rho *[32]byte, col, row uint8) (res poly) {
	var out /*@ @ @*/ poly
	var seed /*@ @ @*/ [34]byte
	initNTTSeed(&seed, rho, col, row)

	xof /*@ @ @*/ := keccak.NewSHAKE128()
	xof.Write(seed[:])
	var buf /*@ @ @*/ [keccak.RateSHAKE128]byte
	b := buf[:]
	j := 0
	//@ invariant 0 <= j && j <= 256 && acc(&out) && acc(&xof) && len(b) == keccak.RateSHAKE128
	//@ invariant forall k int :: 0 <= k && k < len(b) ==> acc(&b[k])
	//@ invariant forall n int :: 0 <= n && n < j ==> 0 <= out[n] && out[n] < 3329
	for j < 256 {
		xof.Read(b)
		j = parseNTTBlock(&out, j, b)
	}
	return out
}

/*@
requires acc(rho, 1/8) && acc(out)
ensures  acc(rho, 1/8) && acc(out)
ensures  forall lane int, n int :: 0 <= lane && lane < 4 && 0 <= n && n < 256 ==> 0 <= out[lane][n] && out[lane][n] < 3329
@*/

func sampleNTT4x(rho *[32]byte, cols, rows [4]uint8, out *[4]poly) {
	var seed0 /*@ @ @*/ [34]byte
	var seed1 /*@ @ @*/ [34]byte
	var seed2 /*@ @ @*/ [34]byte
	var seed3 /*@ @ @*/ [34]byte
	initNTTSeed(&seed0, rho, cols[0], rows[0])
	initNTTSeed(&seed1, rho, cols[1], rows[1])
	initNTTSeed(&seed2, rho, cols[2], rows[2])
	initNTTSeed(&seed3, rho, cols[3], rows[3])

	var xof /*@ @ @*/ keccak.Sponge4x
	xof.InitSHAKE128x4(seed0[:], seed1[:], seed2[:], seed3[:])
	var buf0 /*@ @ @*/ [keccak.RateSHAKE128]byte
	var buf1 /*@ @ @*/ [keccak.RateSHAKE128]byte
	var buf2 /*@ @ @*/ [keccak.RateSHAKE128]byte
	var buf3 /*@ @ @*/ [keccak.RateSHAKE128]byte
	b0, b1, b2, b3 := buf0[:], buf1[:], buf2[:], buf3[:]
	var p0 /*@ @ @*/ poly
	var p1 /*@ @ @*/ poly
	var p2 /*@ @ @*/ poly
	var p3 /*@ @ @*/ poly
	c0, c1, c2, c3 := 0, 0, 0, 0
	//@ invariant 0 <= c0 && c0 <= 256 && 0 <= c1 && c1 <= 256 && 0 <= c2 && c2 <= 256 && 0 <= c3 && c3 <= 256
	//@ invariant acc(&p0) && acc(&p1) && acc(&p2) && acc(&p3) && acc(&xof)
	//@ invariant len(b0) == keccak.RateSHAKE128 && len(b1) == keccak.RateSHAKE128 && len(b2) == keccak.RateSHAKE128 && len(b3) == keccak.RateSHAKE128
	//@ invariant forall k int :: 0 <= k && k < len(b0) ==> acc(&b0[k])
	//@ invariant forall k int :: 0 <= k && k < len(b1) ==> acc(&b1[k])
	//@ invariant forall k int :: 0 <= k && k < len(b2) ==> acc(&b2[k])
	//@ invariant forall k int :: 0 <= k && k < len(b3) ==> acc(&b3[k])
	//@ invariant forall n int :: 0 <= n && n < c0 ==> 0 <= p0[n] && p0[n] < 3329
	//@ invariant forall n int :: 0 <= n && n < c1 ==> 0 <= p1[n] && p1[n] < 3329
	//@ invariant forall n int :: 0 <= n && n < c2 ==> 0 <= p2[n] && p2[n] < 3329
	//@ invariant forall n int :: 0 <= n && n < c3 ==> 0 <= p3[n] && p3[n] < 3329
	for c0 < 256 || c1 < 256 || c2 < 256 || c3 < 256 {
		xof.SqueezeBlocks(b0, b1, b2, b3)
		c0 = parseNTTBlock(&p0, c0, b0)
		c1 = parseNTTBlock(&p1, c1, b1)
		c2 = parseNTTBlock(&p2, c2, b2)
		c3 = parseNTTBlock(&p3, c3, b3)
	}
	out[0] = p0
	out[1] = p1
	out[2] = p2
	out[3] = p3
}

type matBatch struct {
	cols, rows [4]uint8
	outR, outC [4]uint8
	pending    uint8
}

/*@
requires acc(mb) && 0 <= r && r < maxK && 0 <= c && c < maxK && 0 <= mb.pending && mb.pending < 4
ensures  acc(mb) && 0 <= mb.pending && mb.pending == old(mb.pending) + 1 && mb.pending <= 4
ensures  0 <= old(mb.pending) && old(mb.pending) < 4
ensures  mb.outR[int(old(mb.pending))] == uint8(r) && mb.outC[int(old(mb.pending))] == uint8(c)
ensures  forall i int :: 0 <= i && i < int(old(mb.pending)) ==> mb.outR[i] == old(mb.outR[i]) && mb.outC[i] == old(mb.outC[i])
@*/

func (mb *matBatch) push(r, c int, transpose bool) {
	if mb.pending >= 4 || r < 0 || r >= maxK || c < 0 || c >= maxK {
		return
	}
	p := mb.pending
	mb.outR[p] = uint8(r)
	mb.outC[p] = uint8(c)
	if transpose {
		mb.cols[p] = uint8(r)
		mb.rows[p] = uint8(c)
	} else {
		mb.cols[p] = uint8(c)
		mb.rows[p] = uint8(r)
	}
	mb.pending++
}

/*@
requires acc(mb) && acc(rho, 1/8) && acc(mat) && mb.pending == 4
requires forall l int :: 0 <= l && l < 4 ==> 0 <= mb.outR[l] && mb.outR[l] < 4 && 0 <= mb.outC[l] && mb.outC[l] < 4
requires forall i int, j int, n int :: 0 <= i && i < maxK && 0 <= j && j < maxK && 0 <= n && n < 256 ==> 0 <= mat[i][j][n] && mat[i][j][n] < 3329
ensures  acc(mb) && acc(rho, 1/8) && acc(mat) && mb.pending == 0
ensures  forall i int, j int, n int :: 0 <= i && i < maxK && 0 <= j && j < maxK && 0 <= n && n < 256 ==> 0 <= mat[i][j][n] && mat[i][j][n] < 3329
@*/

func (mb *matBatch) flush4(rho *[32]byte, mat *[maxK][maxK]poly) {
	var batch /*@ @ @*/ [4]poly
	sampleNTT4x(rho, mb.cols, mb.rows, &batch)
	//@ invariant 0 <= lane && lane <= 4 && acc(mb, 1/2) && acc(mat) && acc(&batch, 1/2)
	//@ invariant forall l int :: 0 <= l && l < 4 ==> 0 <= mb.outR[l] && mb.outR[l] < 4 && 0 <= mb.outC[l] && mb.outC[l] < 4
	//@ invariant forall l int, n int :: 0 <= l && l < 4 && 0 <= n && n < 256 ==> 0 <= batch[l][n] && batch[l][n] < 3329
	//@ invariant forall i int, j int, n int :: 0 <= i && i < maxK && 0 <= j && j < maxK && 0 <= n && n < 256 ==> 0 <= mat[i][j][n] && mat[i][j][n] < 3329
	for lane := 0; lane < 4; {
		rr := mb.outR[lane]
		cc := mb.outC[lane]
		if rr < maxK && cc < maxK {
			mat[rr][cc] = batch[lane]
		}
		lane++
	}
	mb.pending = 0
}

/*@
requires len(buf) == 128 && forall k int :: 0 <= k && k < 128 ==> acc(&buf[k], 1/8)
ensures  forall k int :: 0 <= k && k < 128 ==> acc(&buf[k], 1/8)
ensures  forall n int :: 0 <= n && n < 256 ==> -2 <= res[n] && res[n] <= 2
@*/

func sampleCBD2(buf []byte) (res poly) {
	var out poly
	if len(buf) < 128 {
		return out
	}
	//@ invariant 0 <= i && i <= 128
	//@ invariant forall k int :: 0 <= k && k < 128 ==> acc(&buf[k], 1/8)
	//@ invariant forall n int :: 0 <= n && n < 2*i ==> -2 <= out[n] && out[n] <= 2
	for i := 0; i < 128; {
		b := buf[i]
		a0 := int16(extractBit(b, 0)) + int16(extractBit(b, 1))
		c0 := int16(extractBit(b, 2)) + int16(extractBit(b, 3))
		out[2*i] = a0 - c0
		a1 := int16(extractBit(b, 4)) + int16(extractBit(b, 5))
		c1 := int16(extractBit(b, 6)) + int16(extractBit(b, 7))
		out[2*i+1] = a1 - c1
		i++
	}
	return out
}

/*@
requires len(buf) == 192 && forall k int :: 0 <= k && k < 192 ==> acc(&buf[k], 1/8)
ensures  forall k int :: 0 <= k && k < 192 ==> acc(&buf[k], 1/8)
ensures  forall n int :: 0 <= n && n < 256 ==> -3 <= res[n] && res[n] <= 3
@*/

func sampleCBD3(buf []byte) (res poly) {
	var out poly
	if len(buf) < 192 {
		return out
	}
	//@ invariant 0 <= i && i <= 64
	//@ invariant forall k int :: 0 <= k && k < 192 ==> acc(&buf[k], 1/8)
	//@ invariant forall n int :: 0 <= n && n < 4*i ==> -3 <= out[n] && out[n] <= 3
	for i := 0; i < 64; {
		b0, b1, b2 := buf[3*i], buf[3*i+1], buf[3*i+2]
		a0 := int16(extractBit(b0, 0)) + int16(extractBit(b0, 1)) + int16(extractBit(b0, 2))
		c0 := int16(extractBit(b0, 3)) + int16(extractBit(b0, 4)) + int16(extractBit(b0, 5))
		out[4*i] = a0 - c0
		a1 := int16(extractBit(b0, 6)) + int16(extractBit(b0, 7)) + int16(extractBit(b1, 0))
		c1 := int16(extractBit(b1, 1)) + int16(extractBit(b1, 2)) + int16(extractBit(b1, 3))
		out[4*i+1] = a1 - c1
		a2 := int16(extractBit(b1, 4)) + int16(extractBit(b1, 5)) + int16(extractBit(b1, 6))
		c2 := int16(extractBit(b1, 7)) + int16(extractBit(b2, 0)) + int16(extractBit(b2, 1))
		out[4*i+2] = a2 - c2
		a3 := int16(extractBit(b2, 2)) + int16(extractBit(b2, 3)) + int16(extractBit(b2, 4))
		c3 := int16(extractBit(b2, 5)) + int16(extractBit(b2, 6)) + int16(extractBit(b2, 7))
		out[4*i+3] = a3 - c3
		i++
	}
	return out
}

/*@
requires acc(sigma, 1/8) && (eta == 2 || eta == 3)
ensures  acc(sigma, 1/8)
ensures  forall n int :: 0 <= n && n < 256 ==> -3 <= res[n] && res[n] <= 3
ensures  eta == 2 ==> forall n int :: 0 <= n && n < 256 ==> -2 <= res[n] && res[n] <= 2
@*/

func prfCBD(sigma *[32]byte, nonce uint8, eta int) (res poly) {
	var prfIn /*@ @ @*/ [33]byte
	//@ invariant 0 <= idx && idx <= 32 && acc(&prfIn) && acc(sigma, 1/8)
	for idx := 0; idx < 32; {
		prfIn[idx] = sigma[idx]
		idx++
	}
	prfIn[32] = byte(nonce)
	var out poly
	if eta == 3 {
		var buf3 /*@ @ @*/ [192]byte
		b3 := buf3[:]
		keccak.SumSHAKE256(b3, prfIn[:])
		out = sampleCBD3(b3)
		subtleext.ClearBytes(b3)
	} else {
		var buf2 /*@ @ @*/ [128]byte
		b2 := buf2[:]
		keccak.SumSHAKE256(b2, prfIn[:])
		out = sampleCBD2(b2)
		subtleext.ClearBytes(b2)
	}
	subtleext.ClearBytes(prfIn[:])
	return out
}
