package mldsa

import (
	"gosuda.org/pqc/internal/keccak"
	"gosuda.org/pqc/internal/subtleext"
)

// Layer 1 Gobra-subset cleanroom FIPS 204 sampling:
// SHAKE128 NTT matrix rejection sampling (1x and 4x batched), SHAKE256 bounded
// secret-key rejection sampling, SampleInBall challenge sampling, and ExpandMask
// (1x and 4x batched) masking vector expansion with proved coefficient bounds.

const mldsaQ = 8380417

/*@
requires acc(out) && 0 <= startJ && startJ <= 256
requires forall n int :: 0 <= n && n < startJ ==> 0 <= out[n] && out[n] < 8380417
ensures  acc(out) && startJ <= nextJ && nextJ <= 256
ensures  forall n int :: 0 <= n && n < nextJ ==> 0 <= out[n] && out[n] < 8380417
@*/

func acceptRejNTTCoeff(out *poly, startJ int, v int32) (nextJ int) {
	if v >= 0 && v < mldsaQ && startJ >= 0 && startJ < 256 {
		out[startJ] = v
		return startJ + 1
	}
	return startJ
}

/*@
requires acc(out) && 0 <= startJ && startJ <= 256 && len(buf) == keccak.RateSHAKE128
requires forall k int :: 0 <= k && k < len(buf) ==> acc(&buf[k], 1/8)
requires forall n int :: 0 <= n && n < startJ ==> 0 <= out[n] && out[n] < 8380417
ensures  acc(out) && startJ <= nextJ && nextJ <= 256
ensures  forall k int :: 0 <= k && k < len(buf) ==> acc(&buf[k], 1/8)
ensures  forall n int :: 0 <= n && n < nextJ ==> 0 <= out[n] && out[n] < 8380417
@*/

func parseRejNTTBlock(out *poly, startJ int, buf []byte) (nextJ int) {
	if len(buf) < keccak.RateSHAKE128 || startJ < 0 || startJ >= 256 {
		return startJ
	}
	j := startJ
	//@ invariant 0 <= blk && blk <= 56 && startJ <= j && j <= 256 && acc(out)
	//@ invariant forall k int :: 0 <= k && k < len(buf) ==> acc(&buf[k], 1/8)
	//@ invariant forall n int :: 0 <= n && n < j ==> 0 <= out[n] && out[n] < 8380417
	for blk := 0; blk < 56 && j < 256; {
		off := 3 * blk
		raw := (uint32(buf[off]) | uint32(buf[off+1])<<8 | uint32(buf[off+2])<<16) & 0x7FFFFF
		j = acceptRejNTTCoeff(out, j, int32(raw))
		blk++
	}
	return j
}

/*@
requires acc(rho, 1/8)
ensures  acc(rho, 1/8)
ensures  forall n int :: 0 <= n && n < 256 ==> 0 <= res[n] && res[n] < 8380417
@*/

func rejNTTPoly(rho *[32]byte, col, row uint8) (res poly) {
	var out /*@ @ @*/ poly
	var seed /*@ @ @*/ [34]byte
	//@ invariant 0 <= idx && idx <= 32 && acc(&seed) && acc(rho, 1/8)
	for idx := 0; idx < 32; {
		seed[idx] = rho[idx]
		idx++
	}
	seed[32] = byte(col)
	seed[33] = byte(row)
	xof /*@ @ @*/ := keccak.NewSHAKE128()
	xof.Write(seed[:])
	var buf /*@ @ @*/ [keccak.RateSHAKE128]byte
	b := buf[:]
	j := 0
	//@ invariant 0 <= j && j <= 256 && acc(&out) && acc(&xof) && len(b) == keccak.RateSHAKE128
	//@ invariant forall k int :: 0 <= k && k < len(b) ==> acc(&b[k])
	//@ invariant forall n int :: 0 <= n && n < j ==> 0 <= out[n] && out[n] < 8380417
	for j < 256 {
		xof.Read(b)
		j = parseRejNTTBlock(&out, j, b)
	}
	return out
}

/*@
requires acc(rho, 1/8) && acc(out)
ensures  acc(rho, 1/8) && acc(out)
ensures  forall lane int, n int :: 0 <= lane && lane < 4 && 0 <= n && n < 256 ==> 0 <= out[lane][n] && out[lane][n] < 8380417
@*/

func rejNTTPoly4x(rho *[32]byte, cols, rows [4]uint8, out *[4]poly) {
	var seed0 /*@ @ @*/ [34]byte
	var seed1 /*@ @ @*/ [34]byte
	var seed2 /*@ @ @*/ [34]byte
	var seed3 /*@ @ @*/ [34]byte
	//@ invariant 0 <= idx && idx <= 32 && acc(rho, 1/8) && acc(&seed0) && acc(&seed1) && acc(&seed2) && acc(&seed3)
	for idx := 0; idx < 32; {
		v := rho[idx]
		seed0[idx] = v
		seed1[idx] = v
		seed2[idx] = v
		seed3[idx] = v
		idx++
	}
	seed0[32], seed0[33] = byte(cols[0]), byte(rows[0])
	seed1[32], seed1[33] = byte(cols[1]), byte(rows[1])
	seed2[32], seed2[33] = byte(cols[2]), byte(rows[2])
	seed3[32], seed3[33] = byte(cols[3]), byte(rows[3])

	var xof /*@ @ @*/ keccak.Sponge4x
	xof.InitSHAKE128x4(seed0[:], seed1[:], seed2[:], seed3[:])
	var buf0 /*@ @ @*/ [keccak.RateSHAKE128]byte
	var buf1 /*@ @ @*/ [keccak.RateSHAKE128]byte
	var buf2 /*@ @ @*/ [keccak.RateSHAKE128]byte
	var buf3 /*@ @ @*/ [keccak.RateSHAKE128]byte
	b0, b1, b2, b3 := buf0[:], buf1[:], buf2[:], buf3[:]
	c0, c1, c2, c3 := 0, 0, 0, 0
	//@ invariant 0 <= c0 && c0 <= 256 && 0 <= c1 && c1 <= 256 && 0 <= c2 && c2 <= 256 && 0 <= c3 && c3 <= 256
	//@ invariant acc(out) && acc(&xof) && len(b0) == keccak.RateSHAKE128 && len(b1) == keccak.RateSHAKE128 && len(b2) == keccak.RateSHAKE128 && len(b3) == keccak.RateSHAKE128
	//@ invariant forall k int :: 0 <= k && k < len(b0) ==> acc(&b0[k])
	//@ invariant forall k int :: 0 <= k && k < len(b1) ==> acc(&b1[k])
	//@ invariant forall k int :: 0 <= k && k < len(b2) ==> acc(&b2[k])
	//@ invariant forall k int :: 0 <= k && k < len(b3) ==> acc(&b3[k])
	//@ invariant forall n int :: 0 <= n && n < c0 ==> 0 <= out[0][n] && out[0][n] < 8380417
	//@ invariant forall n int :: 0 <= n && n < c1 ==> 0 <= out[1][n] && out[1][n] < 8380417
	//@ invariant forall n int :: 0 <= n && n < c2 ==> 0 <= out[2][n] && out[2][n] < 8380417
	//@ invariant forall n int :: 0 <= n && n < c3 ==> 0 <= out[3][n] && out[3][n] < 8380417
	for c0 < 256 || c1 < 256 || c2 < 256 || c3 < 256 {
		xof.SqueezeBlocks(b0, b1, b2, b3)
		c0 = parseRejNTTBlock(&out[0], c0, b0)
		c1 = parseRejNTTBlock(&out[1], c1, b1)
		c2 = parseRejNTTBlock(&out[2], c2, b2)
		c3 = parseRejNTTBlock(&out[3], c3, b3)
	}
}

/*@
requires acc(out) && 0 <= startJ && startJ <= 256 && 0 <= z && z < 16 && (eta == 2 || eta == 4)
requires forall n int :: 0 <= n && n < startJ ==> -eta <= out[n] && out[n] <= eta
ensures  acc(out) && startJ <= nextJ && nextJ <= 256
ensures  forall n int :: 0 <= n && n < nextJ ==> -eta <= out[n] && out[n] <= eta
@*/

func acceptBoundedNibble(out *poly, startJ int, z uint8, eta int32) (nextJ int) {
	if startJ < 0 || startJ >= 256 {
		return startJ
	}
	if eta == 2 {
		if z < 15 {
			rem := int32(z % 5)
			out[startJ] = 2 - rem
			return startJ + 1
		}
		return startJ
	}
	if z < 9 {
		out[startJ] = 4 - int32(z)
		return startJ + 1
	}
	return startJ
}

/*@
requires acc(out) && 0 <= startJ && startJ <= 256 && (eta == 2 || eta == 4) && len(buf) == keccak.RateSHAKE256
requires forall k int :: 0 <= k && k < len(buf) ==> acc(&buf[k], 1/8)
requires forall n int :: 0 <= n && n < startJ ==> -eta <= out[n] && out[n] <= eta
ensures  acc(out) && startJ <= nextJ && nextJ <= 256
ensures  forall k int :: 0 <= k && k < len(buf) ==> acc(&buf[k], 1/8)
ensures  forall n int :: 0 <= n && n < nextJ ==> -eta <= out[n] && out[n] <= eta
@*/

func parseRejBoundedBlock(out *poly, startJ int, buf []byte, eta int32) (nextJ int) {
	if len(buf) < keccak.RateSHAKE256 || startJ < 0 || startJ >= 256 {
		return startJ
	}
	j := startJ
	//@ invariant 0 <= idx && idx <= keccak.RateSHAKE256 && startJ <= j && j <= 256 && acc(out)
	//@ invariant forall k int :: 0 <= k && k < len(buf) ==> acc(&buf[k], 1/8)
	//@ invariant forall n int :: 0 <= n && n < j ==> -eta <= out[n] && out[n] <= eta
	for idx := 0; idx < keccak.RateSHAKE256 && j < 256; {
		lo, hi := unpackNibbles(buf[idx])
		j = acceptBoundedNibble(out, j, lo, eta)
		if j < 256 {
			j = acceptBoundedNibble(out, j, hi, eta)
		}
		idx++
	}
	return j
}

/*@
requires acc(rhop, 1/8) && (eta == 2 || eta == 4)
ensures  acc(rhop, 1/8)
ensures  forall n int :: 0 <= n && n < 256 ==> -eta <= res[n] && res[n] <= eta
@*/

func rejBoundedPoly(rhop *[64]byte, nonce uint16, eta int32) (res poly) {
	var out /*@ @ @*/ poly
	var seed /*@ @ @*/ [66]byte
	//@ invariant 0 <= idx && idx <= 64 && acc(&seed) && acc(rhop, 1/8)
	for idx := 0; idx < 64; {
		seed[idx] = rhop[idx]
		idx++
	}
	seed[64] = byte(nonce & 0xFF)
	seed[65] = byte((nonce >> 8) & 0xFF)
	xof /*@ @ @*/ := keccak.NewSHAKE256()
	xof.Write(seed[:])
	var buf /*@ @ @*/ [keccak.RateSHAKE256]byte
	b := buf[:]
	j := 0
	//@ invariant 0 <= j && j <= 256 && acc(&out) && acc(&xof) && len(b) == keccak.RateSHAKE256
	//@ invariant forall k int :: 0 <= k && k < len(b) ==> acc(&b[k])
	//@ invariant forall n int :: 0 <= n && n < j ==> -eta <= out[n] && out[n] <= eta
	for j < 256 {
		xof.Read(b)
		j = parseRejBoundedBlock(&out, j, b, eta)
	}
	xof.Zeroize()
	subtleext.ClearBytes(seed[:])
	subtleext.ClearBytes(b)
	return out
}

/*@
requires acc(xof) && acc(pos) && 0 <= *pos && *pos <= keccak.RateSHAKE256 && len(buf) == keccak.RateSHAKE256
requires forall k int :: 0 <= k && k < len(buf) ==> acc(&buf[k])
ensures  acc(xof) && acc(pos) && 0 < *pos && *pos <= keccak.RateSHAKE256
ensures  forall k int :: 0 <= k && k < len(buf) ==> acc(&buf[k])
@*/

func nextBallByte(xof *keccak.Sponge, buf []byte, pos *int) byte {
	if len(buf) != keccak.RateSHAKE256 {
		return 0
	}
	p := *pos
	if p < 0 || p >= keccak.RateSHAKE256 {
		xof.Read(buf)
		*pos = 1
		return buf[0]
	}
	*pos = p + 1
	return buf[p]
}

/*@
requires acc(xof) && acc(pos) && 0 <= *pos && *pos <= keccak.RateSHAKE256 && len(buf) == keccak.RateSHAKE256
requires 0 <= limit && limit < 256
requires forall k int :: 0 <= k && k < len(buf) ==> acc(&buf[k])
ensures  acc(xof) && acc(pos) && 0 <= *pos && *pos <= keccak.RateSHAKE256
ensures  forall k int :: 0 <= k && k < len(buf) ==> acc(&buf[k])
ensures  0 <= j && j <= limit
@*/

func drawBallIndex(xof *keccak.Sponge, buf []byte, pos *int, limit int) (j int) {
	//@ invariant acc(xof) && acc(pos) && 0 <= *pos && *pos <= keccak.RateSHAKE256 && len(buf) == keccak.RateSHAKE256
	//@ invariant forall k int :: 0 <= k && k < len(buf) ==> acc(&buf[k])
	for {
		b := int(nextBallByte(xof, buf, pos))
		if b >= 0 && b <= limit {
			return b
		}
	}
}

/*@
requires 0 <= tau && tau <= 256
requires forall i int :: 0 <= i && i < len(ctilde) ==> acc(&ctilde[i], 1/8)
ensures  forall i int :: 0 <= i && i < len(ctilde) ==> acc(&ctilde[i], 1/8)
ensures  forall n int :: 0 <= n && n < 256 ==> -1 <= res[n] && res[n] <= 1
@*/

func sampleInBall(ctilde []byte, tau int) (res poly) {
	var c poly
	if tau < 0 || tau > 256 {
		return c
	}
	xof /*@ @ @*/ := keccak.NewSHAKE256()
	xof.Write(ctilde)
	var buf /*@ @ @*/ [keccak.RateSHAKE256]byte
	b := buf[:]
	xof.Read(b)
	var signs uint64
	//@ invariant 0 <= i && i <= 8 && len(b) == keccak.RateSHAKE256
	//@ invariant forall k int :: 0 <= k && k < len(b) ==> acc(&b[k])
	for i := 0; i < 8; {
		signs |= uint64(b[i]) << uint(8*i)
		i++
	}
	pos /*@ @ @*/ := 8
	//@ invariant 256-tau <= i && i <= 256 && acc(&xof) && acc(&pos) && 0 <= pos && pos <= keccak.RateSHAKE256 && len(b) == keccak.RateSHAKE256
	//@ invariant forall k int :: 0 <= k && k < len(b) ==> acc(&b[k])
	//@ invariant forall n int :: 0 <= n && n < 256 ==> -1 <= c[n] && c[n] <= 1
	for i := 256 - tau; i < 256; {
		j := drawBallIndex(&xof, b, &pos, i)
		if j >= 0 && j < 256 {
			c[i] = c[j]
			c[j] = 1 - 2*int32(lowBitU64(signs)) //nolint:gosec // bit in {0, 1}
		}
		signs >>= 1
		i++
	}
	xof.Zeroize()
	subtleext.ClearBytes(b)
	return c
}

/*@
requires acc(rhopp, 1/8)
requires (spec.gamma1 == 131072 && spec.polyZBytes == 576) || (spec.gamma1 == 524288 && spec.polyZBytes == 640)
ensures  acc(rhopp, 1/8)
ensures  forall n int :: 0 <= n && n < 256 ==> -spec.gamma1 < res[n] && res[n] <= spec.gamma1
@*/

func expandMaskPoly(rhopp *[64]byte, nonce uint16, spec paramSpec) (res poly) {
	zLen := spec.polyZBytes
	if zLen < 0 || zLen > 640 {
		return poly{}
	}
	var seed /*@ @ @*/ [66]byte
	//@ invariant 0 <= idx && idx <= 64 && acc(&seed) && acc(rhopp, 1/8)
	for idx := 0; idx < 64; {
		seed[idx] = rhopp[idx]
		idx++
	}
	seed[64] = byte(nonce & 0xFF)
	seed[65] = byte((nonce >> 8) & 0xFF)
	var buf /*@ @ @*/ [640]byte
	zSlice := sliceRange(buf[:], 0, zLen)
	keccak.SumSHAKE256(zSlice, seed[:])
	var out /*@ @ @*/ poly
	unpackZ(&out, zSlice, spec.gamma1)
	subtleext.ClearBytes(seed[:])
	subtleext.ClearBytes(zSlice)
	return out
}

/*@
requires acc(rhopp, 1/8) && acc(out)
requires (spec.gamma1 == 131072 && spec.polyZBytes == 576) || (spec.gamma1 == 524288 && spec.polyZBytes == 640)
ensures  acc(rhopp, 1/8) && acc(out)
ensures  forall lane int, n int :: 0 <= lane && lane < 4 && 0 <= n && n < 256 ==> -spec.gamma1 < out[lane][n] && out[lane][n] <= spec.gamma1
@*/

func expandMask4x(rhopp *[64]byte, nonces [4]uint16, spec paramSpec, out *[4]poly) {
	zLen := spec.polyZBytes
	if zLen < 0 || zLen > 640 {
		return
	}
	var seed0 /*@ @ @*/ [66]byte
	var seed1 /*@ @ @*/ [66]byte
	var seed2 /*@ @ @*/ [66]byte
	var seed3 /*@ @ @*/ [66]byte
	//@ invariant 0 <= idx && idx <= 64 && acc(rhopp, 1/8) && acc(&seed0) && acc(&seed1) && acc(&seed2) && acc(&seed3)
	for idx := 0; idx < 64; {
		v := rhopp[idx]
		seed0[idx] = v
		seed1[idx] = v
		seed2[idx] = v
		seed3[idx] = v
		idx++
	}
	seed0[64], seed0[65] = byte(nonces[0]&0xFF), byte((nonces[0]>>8)&0xFF)
	seed1[64], seed1[65] = byte(nonces[1]&0xFF), byte((nonces[1]>>8)&0xFF)
	seed2[64], seed2[65] = byte(nonces[2]&0xFF), byte((nonces[2]>>8)&0xFF)
	seed3[64], seed3[65] = byte(nonces[3]&0xFF), byte((nonces[3]>>8)&0xFF)

	var xof /*@ @ @*/ keccak.Sponge4x
	xof.InitSHAKE256x4(seed0[:], seed1[:], seed2[:], seed3[:])
	var buf0 /*@ @ @*/ [640]byte
	var buf1 /*@ @ @*/ [640]byte
	var buf2 /*@ @ @*/ [640]byte
	var buf3 /*@ @ @*/ [640]byte
	z0 := sliceRange(buf0[:], 0, zLen)
	z1 := sliceRange(buf1[:], 0, zLen)
	z2 := sliceRange(buf2[:], 0, zLen)
	z3 := sliceRange(buf3[:], 0, zLen)
	xof.ReadExact(z0, z1, z2, z3)
	xof.Zeroize()

	unpackZ(&out[0], z0, spec.gamma1)
	unpackZ(&out[1], z1, spec.gamma1)
	unpackZ(&out[2], z2, spec.gamma1)
	unpackZ(&out[3], z3, spec.gamma1)

	subtleext.ClearBytes(seed0[:])
	subtleext.ClearBytes(seed1[:])
	subtleext.ClearBytes(seed2[:])
	subtleext.ClearBytes(seed3[:])
	subtleext.ClearBytes(z0)
	subtleext.ClearBytes(z1)
	subtleext.ClearBytes(z2)
	subtleext.ClearBytes(z3)
}

/*@
requires acc(rhopp, 1/8) && acc(y) && (spec.l == 4 || spec.l == 5 || spec.l == 7)
requires (spec.gamma1 == 131072 && spec.polyZBytes == 576) || (spec.gamma1 == 524288 && spec.polyZBytes == 640)
ensures  acc(rhopp, 1/8) && acc(y)
ensures  forall j int, n int :: 0 <= j && j < spec.l && 0 <= n && n < 256 ==> -spec.gamma1 < y[j][n] && y[j][n] <= spec.gamma1
@*/

func expandMaskVec(rhopp *[64]byte, kappa uint16, spec paramSpec, y *[maxL]poly) {
	var batch /*@ @ @*/ [4]poly
	expandMask4x(rhopp, [4]uint16{kappa, kappa + 1, kappa + 2, kappa + 3}, spec, &batch)
	y[0] = batch[0]
	y[1] = batch[1]
	y[2] = batch[2]
	y[3] = batch[3]
	if spec.l == 5 {
		y[4] = expandMaskPoly(rhopp, kappa+4, spec)
	} else if spec.l == 7 {
		expandMask4x(rhopp, [4]uint16{kappa + 4, kappa + 5, kappa + 6, kappa + 6}, spec, &batch)
		y[4] = batch[0]
		y[5] = batch[1]
		y[6] = batch[2]
	}
	//@ invariant 0 <= lane && lane <= 4 && acc(&batch)
	for lane := 0; lane < 4; {
		clearPoly(&batch[lane])
		lane++
	}
}
