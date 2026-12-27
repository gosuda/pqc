package mlkem

import (
	"gosuda.org/pqc/internal/kernels"
	"gosuda.org/pqc/internal/subtleext"
)

// Layer 1 Gobra-subset FIPS 203 polynomial compression, decompression, and 12-bit vector codecs.

/*@
requires len(dst) == 320 && acc(p, 1/8)
requires forall k int :: 0 <= k && k < 320 ==> acc(&dst[k])
ensures  acc(p, 1/8) && forall k int :: 0 <= k && k < 320 ==> acc(&dst[k])
@*/

func compressPolyU10(dst []byte, p *poly) {
	if len(dst) < 320 {
		return
	}
	//@ invariant 0 <= i && i <= 64 && acc(p, 1/8)
	//@ invariant forall k int :: 0 <= k && k < 320 ==> acc(&dst[k])
	for i := 0; i < 64; {
		c0 := kernels.Compress10(kernels.MLKEMCanonicalize(p[4*i]))
		c1 := kernels.Compress10(kernels.MLKEMCanonicalize(p[4*i+1]))
		c2 := kernels.Compress10(kernels.MLKEMCanonicalize(p[4*i+2]))
		c3 := kernels.Compress10(kernels.MLKEMCanonicalize(p[4*i+3]))
		off := 5 * i
		dst[off] = byte(c0 & 0xFF)
		dst[off+1] = byte(((c0 >> 8) | (c1 << 2)) & 0xFF)
		dst[off+2] = byte(((c1 >> 6) | (c2 << 4)) & 0xFF)
		dst[off+3] = byte(((c2 >> 4) | (c3 << 6)) & 0xFF)
		dst[off+4] = byte((c3 >> 2) & 0xFF)
		i++
	}
}

/*@
requires acc(dst) && len(src) == 320
requires forall k int :: 0 <= k && k < 320 ==> acc(&src[k], 1/8)
ensures  acc(dst) && forall k int :: 0 <= k && k < 320 ==> acc(&src[k], 1/8)
ensures  forall i int :: 0 <= i && i < 256 ==> 0 <= dst[i] && dst[i] < 3329
@*/

func decompressPolyU10(dst *poly, src []byte) {
	if len(src) < 320 {
		return
	}
	//@ invariant 0 <= i && i <= 64 && acc(dst)
	//@ invariant forall k int :: 0 <= k && k < 320 ==> acc(&src[k], 1/8)
	//@ invariant forall n int :: 0 <= n && n < 4*i ==> 0 <= dst[n] && dst[n] < 3329
	for i := 0; i < 64; {
		var c /*@ @ @*/ [4]uint16
		unpack10Quad(&c, sliceRange(src, 5*i, 5*i+5))
		dst[4*i] = int16(kernels.Decompress10(c[0]))   //nolint:gosec // <= 3328
		dst[4*i+1] = int16(kernels.Decompress10(c[1])) //nolint:gosec // <= 3328
		dst[4*i+2] = int16(kernels.Decompress10(c[2])) //nolint:gosec // <= 3328
		dst[4*i+3] = int16(kernels.Decompress10(c[3])) //nolint:gosec // <= 3328
		i++
	}
}

/*@
requires len(dst) == 352 && acc(p, 1/8)
requires forall k int :: 0 <= k && k < 352 ==> acc(&dst[k])
ensures  acc(p, 1/8) && forall k int :: 0 <= k && k < 352 ==> acc(&dst[k])
@*/

func compressPolyU11(dst []byte, p *poly) {
	if len(dst) < 352 {
		return
	}
	//@ invariant 0 <= i && i <= 32 && acc(p, 1/8)
	//@ invariant forall k int :: 0 <= k && k < 352 ==> acc(&dst[k])
	for i := 0; i < 32; {
		var c /*@ @ @*/ [8]uint16
		//@ invariant 0 <= j && j <= 8 && acc(p, 1/8) && acc(&c)
		for j := 0; j < 8; {
			c[j] = kernels.Compress11(kernels.MLKEMCanonicalize(p[8*i+j]))
			j++
		}
		pack11Block(sliceRange(dst, 11*i, 11*i+11), &c)
		i++
	}
}

/*@
requires len(dst) == 11 && acc(c, 1/8)
requires forall k int :: 0 <= k && k < 11 ==> acc(&dst[k])
ensures  acc(c, 1/8) && forall k int :: 0 <= k && k < 11 ==> acc(&dst[k])
@*/

func pack11Block(dst []byte, c *[8]uint16) {
	if len(dst) < 11 {
		return
	}
	dst[0] = byte(c[0] & 0xFF)
	dst[1] = byte(((c[0] >> 8) | (c[1] << 3)) & 0xFF)
	dst[2] = byte(((c[1] >> 5) | (c[2] << 6)) & 0xFF)
	dst[3] = byte((c[2] >> 2) & 0xFF)
	dst[4] = byte(((c[2] >> 10) | (c[3] << 1)) & 0xFF)
	dst[5] = byte(((c[3] >> 7) | (c[4] << 4)) & 0xFF)
	dst[6] = byte(((c[4] >> 4) | (c[5] << 7)) & 0xFF)
	dst[7] = byte((c[5] >> 1) & 0xFF)
	dst[8] = byte(((c[5] >> 9) | (c[6] << 2)) & 0xFF)
	dst[9] = byte(((c[6] >> 6) | (c[7] << 5)) & 0xFF)
	dst[10] = byte((c[7] >> 3) & 0xFF)
}

/*@
requires acc(dst) && len(src) == 352
requires forall k int :: 0 <= k && k < 352 ==> acc(&src[k], 1/8)
ensures  acc(dst) && forall k int :: 0 <= k && k < 352 ==> acc(&src[k], 1/8)
ensures  forall i int :: 0 <= i && i < 256 ==> 0 <= dst[i] && dst[i] < 3329
@*/

func decompressPolyU11(dst *poly, src []byte) {
	if len(src) < 352 {
		return
	}
	//@ invariant 0 <= i && i <= 32 && acc(dst)
	//@ invariant forall k int :: 0 <= k && k < 352 ==> acc(&src[k], 1/8)
	//@ invariant forall n int :: 0 <= n && n < 8*i ==> 0 <= dst[n] && dst[n] < 3329
	for i := 0; i < 32; {
		var c /*@ @ @*/ [8]uint16
		unpack11Block(&c, sliceRange(src, 11*i, 11*i+11))
		//@ invariant 0 <= j && j <= 8 && acc(dst) && acc(&c)
		//@ invariant forall m int :: 0 <= m && m < 8 ==> 0 <= c[m] && c[m] < 2048
		//@ invariant forall n int :: 0 <= n && n < 8*i+j ==> 0 <= dst[n] && dst[n] < 3329
		for j := 0; j < 8; {
			dst[8*i+j] = int16(kernels.Decompress11(c[j])) //nolint:gosec // <= 3328
			j++
		}
		i++
	}
}

/*@
requires (du == 10 && len(dst) == 320) || (du == 11 && len(dst) == 352)
requires acc(u, 1/8) && forall k int :: 0 <= k && k < len(dst) ==> acc(&dst[k])
ensures  acc(u, 1/8) && forall k int :: 0 <= k && k < len(dst) ==> acc(&dst[k])
@*/

func compressPolyU(dst []byte, u *poly, du int) {
	if du == 11 {
		compressPolyU11(dst, u)
		return
	}
	compressPolyU10(dst, u)
}

/*@
requires acc(dst) && ((du == 10 && len(src) == 320) || (du == 11 && len(src) == 352))
requires forall k int :: 0 <= k && k < len(src) ==> acc(&src[k], 1/8)
ensures  acc(dst) && forall k int :: 0 <= k && k < len(src) ==> acc(&src[k], 1/8)
ensures  forall i int :: 0 <= i && i < 256 ==> 0 <= dst[i] && dst[i] < 3329
@*/

func decompressPolyU(dst *poly, src []byte, du int) {
	if du == 11 {
		decompressPolyU11(dst, src)
		return
	}
	decompressPolyU10(dst, src)
}

/*@
requires (dv == 4 && len(dst) == 128) || (dv == 5 && len(dst) == 160)
requires acc(p, 1/8) && forall k int :: 0 <= k && k < len(dst) ==> acc(&dst[k])
ensures  acc(p, 1/8) && forall k int :: 0 <= k && k < len(dst) ==> acc(&dst[k])
@*/

func compressPolyV(dst []byte, p *poly, dv int) {
	if dv == 5 {
		compressPolyV5(dst, p)
		return
	}
	if len(dst) < 128 {
		return
	}
	//@ invariant 0 <= i && i <= 128 && acc(p, 1/8)
	//@ invariant forall k int :: 0 <= k && k < 128 ==> acc(&dst[k])
	for i := 0; i < 128; {
		c0 := kernels.Compress4(kernels.MLKEMCanonicalize(p[2*i]))
		c1 := kernels.Compress4(kernels.MLKEMCanonicalize(p[2*i+1]))
		dst[i] = byte(c0 | (c1 << 4))
		i++
	}
}

/*@
requires len(dst) == 160 && acc(p, 1/8)
requires forall k int :: 0 <= k && k < 160 ==> acc(&dst[k])
ensures  acc(p, 1/8) && forall k int :: 0 <= k && k < 160 ==> acc(&dst[k])
@*/

func compressPolyV5(dst []byte, p *poly) {
	if len(dst) < 160 {
		return
	}
	//@ invariant 0 <= i && i <= 32 && acc(p, 1/8)
	//@ invariant forall k int :: 0 <= k && k < 160 ==> acc(&dst[k])
	for i := 0; i < 32; {
		var c [8]uint8
		//@ invariant 0 <= j && j <= 8 && acc(p, 1/8)
		for j := 0; j < 8; {
			c[j] = kernels.Compress5(kernels.MLKEMCanonicalize(p[8*i+j]))
			j++
		}
		off := 5 * i
		dst[off] = byte(c[0] | (c[1] << 5))
		dst[off+1] = byte((c[1] >> 3) | (c[2] << 2) | (c[3] << 7))
		dst[off+2] = byte((c[3] >> 1) | (c[4] << 4))
		dst[off+3] = byte((c[4] >> 4) | (c[5] << 1) | (c[6] << 6))
		dst[off+4] = byte((c[6] >> 2) | (c[7] << 3))
		i++
	}
}

/*@
requires acc(dst) && ((dv == 4 && len(src) == 128) || (dv == 5 && len(src) == 160))
requires forall k int :: 0 <= k && k < len(src) ==> acc(&src[k], 1/8)
ensures  acc(dst) && forall k int :: 0 <= k && k < len(src) ==> acc(&src[k], 1/8)
ensures  forall i int :: 0 <= i && i < 256 ==> 0 <= dst[i] && dst[i] < 3329
@*/

func decompressPolyV(dst *poly, src []byte, dv int) {
	if dv == 5 {
		decompressPolyV5(dst, src)
		return
	}
	if len(src) < 128 {
		return
	}
	//@ invariant 0 <= i && i <= 128 && acc(dst)
	//@ invariant forall k int :: 0 <= k && k < 128 ==> acc(&src[k], 1/8)
	//@ invariant forall n int :: 0 <= n && n < 2*i ==> 0 <= dst[n] && dst[n] < 3329
	for i := 0; i < 128; {
		c0, c1 := unpack4Pair(src[i])
		dst[2*i] = int16(kernels.Decompress4(c0))   //nolint:gosec // <= 3328
		dst[2*i+1] = int16(kernels.Decompress4(c1)) //nolint:gosec // <= 3328
		i++
	}
}

/*@
requires acc(dst) && len(src) == 160
requires forall k int :: 0 <= k && k < 160 ==> acc(&src[k], 1/8)
ensures  acc(dst) && forall k int :: 0 <= k && k < 160 ==> acc(&src[k], 1/8)
ensures  forall i int :: 0 <= i && i < 256 ==> 0 <= dst[i] && dst[i] < 3329
@*/

func decompressPolyV5(dst *poly, src []byte) {
	if len(src) < 160 {
		return
	}
	//@ invariant 0 <= i && i <= 32 && acc(dst)
	//@ invariant forall k int :: 0 <= k && k < 160 ==> acc(&src[k], 1/8)
	//@ invariant forall n int :: 0 <= n && n < 8*i ==> 0 <= dst[n] && dst[n] < 3329
	for i := 0; i < 32; {
		var c /*@ @ @*/ [8]uint8
		unpack5Block(&c, sliceRange(src, 5*i, 5*i+5))
		//@ invariant 0 <= j && j <= 8 && acc(dst) && acc(&c)
		//@ invariant forall m int :: 0 <= m && m < 8 ==> 0 <= c[m] && c[m] < 32
		//@ invariant forall n int :: 0 <= n && n < 8*i+j ==> 0 <= dst[n] && dst[n] < 3329
		for j := 0; j < 8; {
			dst[8*i+j] = int16(kernels.Decompress5(c[j])) //nolint:gosec // <= 3328
			j++
		}
		i++
	}
}

/*@
requires acc(dst) && acc(p, 1/8)
ensures  acc(dst) && acc(p, 1/8)
@*/

func encodeMsg(dst *[32]byte, p *poly) {
	//@ invariant 0 <= i && i <= 32 && acc(dst) && acc(p, 1/8)
	for i := 0; i < 32; {
		var b uint8
		//@ invariant 0 <= j && j <= 8 && acc(p, 1/8)
		for j := 0; j < 8; {
			bit := kernels.Compress1(kernels.MLKEMCanonicalize(p[8*i+j]))
			b |= bit << uint(j)
			j++
		}
		dst[i] = byte(b)
		i++
	}
}

/*@
requires acc(dst) && acc(m, 1/8)
ensures  acc(dst) && acc(m, 1/8)
ensures  forall i int :: 0 <= i && i < 256 ==> 0 <= dst[i] && dst[i] < 3329
@*/

func decodeMsg(dst *poly, m *[32]byte) {
	//@ invariant 0 <= i && i <= 32 && acc(dst) && acc(m, 1/8)
	//@ invariant forall n int :: 0 <= n && n < 8*i ==> 0 <= dst[n] && dst[n] < 3329
	for i := 0; i < 32; {
		b := m[i]
		//@ invariant 0 <= j && j <= 8 && acc(dst) && acc(m, 1/8)
		//@ invariant forall n int :: 0 <= n && n < 8*i+j ==> 0 <= dst[n] && dst[n] < 3329
		for j := 0; j < 8; {
			dst[8*i+j] = int16(kernels.Decompress1(extractBit(b, uint(j)))) //nolint:gosec // 0 or 1665
			j++
		}
		i++
	}
}

/*@
requires forall i int :: 0 <= i && i < len(src) ==> acc(&src[i], 1/8)
ensures  forall i int :: 0 <= i && i < len(src) ==> acc(&src[i], 1/8)
@*/

func validatePolyVec12Canonical(k int, src []byte) bool {
	if k < 2 || k > maxK || len(src) != 384*k {
		return false
	}
	var tmp /*@ @ @*/ poly
	var blk /*@ @ @*/ [384]byte
	var ok uint8 = 1
	//@ invariant 0 <= i && i <= k && acc(&tmp) && acc(&blk)
	//@ invariant forall j int :: 0 <= j && j < len(src) ==> acc(&src[j], 1/8)
	for i := 0; i < k; {
		off := 384 * i
		if off < 0 || off+384 > len(src) {
			clearPoly(&tmp)
			subtleext.ClearBytes(blk[:])
			return false
		}
		copy(blk[:], sliceRange(src, off, off+384) /*@, perm(1/16) @*/)
		ok &= kernels.MLKEMPolyDecode12((*[256]int16)(&tmp), &blk)
		i++
	}
	clearPoly(&tmp)
	subtleext.ClearBytes(blk[:])
	return ok == 1
}

/*@
requires forall i int :: 0 <= i && i < len(ek) ==> acc(&ek[i], 1/8)
ensures  forall i int :: 0 <= i && i < len(ek) ==> acc(&ek[i], 1/8)
@*/

func validateEKCanonical(k int, ek []byte) bool {
	if k < 2 || k > maxK || len(ek) != 384*k+32 {
		return false
	}
	return validatePolyVec12Canonical(k, ek[:384*k])
}

/*@
requires 2 <= k && k <= maxK && acc(v, 1/8) && len(dst) >= 384*k
requires forall i int :: 0 <= i && i < 384*k ==> acc(&dst[i])
ensures  acc(v, 1/8) && forall i int :: 0 <= i && i < 384*k ==> acc(&dst[i])
@*/

func encodePolyVec12(dst []byte, v *[maxK]poly, k int) {
	if k < 2 || k > maxK {
		return
	}
	var blk /*@ @ @*/ [384]byte
	//@ invariant 0 <= i && i <= k && acc(v, 1/8) && acc(&blk)
	//@ invariant forall j int :: 0 <= j && j < 384*k ==> acc(&dst[j])
	for i := 0; i < k; {
		kernels.MLKEMPolyEncode12(&blk, (*[256]int16)(&v[i]))
		copy(sliceRange(dst, 384*i, 384*i+384), blk[:] /*@, perm(1/16) @*/)
		i++
	}
	subtleext.ClearBytes(blk[:])
}

/*@
requires 2 <= k && k <= maxK && acc(dst) && len(src) >= 384*k
requires forall i int :: 0 <= i && i < 384*k ==> acc(&src[i], 1/8)
ensures  acc(dst) && forall i int :: 0 <= i && i < 384*k ==> acc(&src[i], 1/8)
ensures  forall r int, n int :: 0 <= r && r < k && 0 <= n && n < 256 ==> 0 <= dst[r][n] && dst[r][n] < 4096
@*/

func decodePolyVec12(dst *[maxK]poly, src []byte, k int) {
	if k < 2 || k > maxK {
		return
	}
	var blk /*@ @ @*/ [384]byte
	//@ invariant 0 <= i && i <= k && acc(dst) && acc(&blk)
	//@ invariant forall j int :: 0 <= j && j < 384*k ==> acc(&src[j], 1/8)
	//@ invariant forall r int, n int :: 0 <= r && r < i && 0 <= n && n < 256 ==> 0 <= dst[r][n] && dst[r][n] < 4096
	for i := 0; i < k; {
		copy(blk[:], sliceRange(src, 384*i, 384*i+384) /*@, perm(1/16) @*/)
		kernels.MLKEMPolyDecode12((*[256]int16)(&dst[i]), &blk)
		i++
	}
	subtleext.ClearBytes(blk[:])
}
