package mldsa

// Layer 1 Gobra-verified FIPS 204 bit-packing helpers (classic loops, zero clear() builtins,
// zero panics, zero BCE), delegating bitwise extraction to pqctv-verified leaves in
// sample_leaves.go and pack_leaves.go.

const (
	polyT1Bytes         = 320
	polyT0Bytes         = 416
	packT0Half    int32 = 1 << 12
	packZ18Gamma1 int32 = 1 << 17
	packZ20Gamma1 int32 = 1 << 19
)

type poly = [256]int32

/*@
requires len(dst) == polyT1Bytes && acc(a, 1/8)
requires forall k int :: 0 <= k && k < len(dst) ==> acc(&dst[k])
ensures  acc(a, 1/8) && forall k int :: 0 <= k && k < len(dst) ==> acc(&dst[k])
@*/

func packT1(dst []byte, a *poly) {
	if len(dst) < polyT1Bytes {
		return
	}
	//@ invariant 0 <= i && i <= 64 && acc(a, 1/8)
	//@ invariant forall k int :: 0 <= k && k < len(dst) ==> acc(&dst[k])
	for i := 0; i < 64; {
		c0, c1, c2, c3 := uint32(a[4*i]), uint32(a[4*i+1]), uint32(a[4*i+2]), uint32(a[4*i+3]) //nolint:gosec // 10-bit unsigned t1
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
requires acc(dst) && len(src) == polyT1Bytes
requires forall k int :: 0 <= k && k < len(src) ==> acc(&src[k], 1/8)
ensures  acc(dst) && forall k int :: 0 <= k && k < len(src) ==> acc(&src[k], 1/8)
ensures  forall i int :: 0 <= i && i < 256 ==> 0 <= dst[i] && dst[i] < 1024
@*/

func unpackT1(dst *poly, src []byte) {
	if len(src) < polyT1Bytes {
		return
	}
	//@ invariant 0 <= i && i <= 64 && acc(dst)
	//@ invariant forall k int :: 0 <= k && k < len(src) ==> acc(&src[k], 1/8)
	//@ invariant forall n int :: 0 <= n && n < 4*i ==> 0 <= dst[n] && dst[n] < 1024
	for i := 0; i < 64; {
		off := 5 * i
		lo := unpackT1PairLo(src[off], src[off+1], src[off+2])
		hi := unpackT1PairHi(src[off+2], src[off+3], src[off+4])
		dst[4*i] = int32(lo % 65536)
		dst[4*i+1] = int32(lo / 65536) //nolint:gosec // < 1024
		dst[4*i+2] = int32(hi % 65536)
		dst[4*i+3] = int32(hi / 65536) //nolint:gosec // < 1024
		i++
	}
}

/*@
requires len(dst) == polyT0Bytes && acc(a, 1/8)
requires forall k int :: 0 <= k && k < len(dst) ==> acc(&dst[k])
ensures  acc(a, 1/8) && forall k int :: 0 <= k && k < len(dst) ==> acc(&dst[k])
@*/

func packT0(dst []byte, a *poly) {
	if len(dst) < polyT0Bytes {
		return
	}
	//@ invariant 0 <= i && i <= 32 && acc(a, 1/8)
	//@ invariant forall k int :: 0 <= k && k < len(dst) ==> acc(&dst[k])
	for i := 0; i < 32; {
		var t /*@ @ @*/ [8]uint32
		//@ invariant 0 <= j && j <= 8 && acc(a, 1/8) && acc(&t)
		for j := 0; j < 8; {
			t[j] = uint32(packT0Half - a[8*i+j]) //nolint:gosec // t0 in (-2^12, 2^12] => half-t0 in [0, 2^13-1]
			j++
		}
		pack13Block(sliceRange(dst, 13*i, 13*i+13), &t)
		i++
	}
}

/*@
requires len(dst) == 13 && acc(t, 1/8)
requires forall k int :: 0 <= k && k < 13 ==> acc(&dst[k])
ensures  acc(t, 1/8) && forall k int :: 0 <= k && k < 13 ==> acc(&dst[k])
@*/

func pack13Block(dst []byte, t *[8]uint32) {
	if len(dst) < 13 {
		return
	}
	dst[0] = byte(t[0] & 0xFF)
	dst[1] = byte(((t[0] >> 8) | (t[1] << 5)) & 0xFF)
	dst[2] = byte((t[1] >> 3) & 0xFF)
	dst[3] = byte(((t[1] >> 11) | (t[2] << 2)) & 0xFF)
	dst[4] = byte(((t[2] >> 6) | (t[3] << 7)) & 0xFF)
	dst[5] = byte((t[3] >> 1) & 0xFF)
	dst[6] = byte(((t[3] >> 9) | (t[4] << 4)) & 0xFF)
	dst[7] = byte((t[4] >> 4) & 0xFF)
	dst[8] = byte(((t[4] >> 12) | (t[5] << 1)) & 0xFF)
	dst[9] = byte(((t[5] >> 7) | (t[6] << 6)) & 0xFF)
	dst[10] = byte((t[6] >> 2) & 0xFF)
	dst[11] = byte(((t[6] >> 10) | (t[7] << 3)) & 0xFF)
	dst[12] = byte((t[7] >> 5) & 0xFF)
}

/*@
requires acc(dst) && len(src) == polyT0Bytes
requires forall k int :: 0 <= k && k < len(src) ==> acc(&src[k], 1/8)
ensures  acc(dst) && forall k int :: 0 <= k && k < len(src) ==> acc(&src[k], 1/8)
ensures  forall i int :: 0 <= i && i < 256 ==> -4096 < dst[i] && dst[i] <= 4096
@*/

func unpackT0(dst *poly, src []byte) {
	if len(src) < polyT0Bytes {
		return
	}
	//@ invariant 0 <= i && i <= 32 && acc(dst)
	//@ invariant forall k int :: 0 <= k && k < len(src) ==> acc(&src[k], 1/8)
	//@ invariant forall n int :: 0 <= n && n < 8*i ==> -4096 < dst[n] && dst[n] <= 4096
	for i := 0; i < 32; {
		var t /*@ @ @*/ [8]uint32
		unpack13Block(&t, sliceRange(src, 13*i, 13*i+13))
		//@ invariant 0 <= j && j <= 8 && acc(dst) && acc(&t)
		//@ invariant forall m int :: 0 <= m && m < 8 ==> 0 <= t[m] && t[m] < 8192
		//@ invariant forall n int :: 0 <= n && n < 8*i+j ==> -4096 < dst[n] && dst[n] <= 4096
		for j := 0; j < 8; {
			dst[8*i+j] = packT0Half - int32(t[j]) //nolint:gosec // 13-bit value < 8192
			j++
		}
		i++
	}
}

/*@
requires acc(t) && len(b) == 13
requires forall k int :: 0 <= k && k < 13 ==> acc(&b[k], 1/8)
ensures  acc(t) && forall k int :: 0 <= k && k < 13 ==> acc(&b[k], 1/8)
ensures  forall j int :: 0 <= j && j < 8 ==> 0 <= t[j] && t[j] < 8192
@*/

func unpack13Block(t *[8]uint32, b []byte) {
	if len(b) < 13 {
		return
	}
	p0 := unpack13Pair0(b[0], b[1], b[2], b[3])
	p1 := unpack13Pair1(b[3], b[4], b[5], b[6])
	p2 := unpack13Pair2(b[6], b[7], b[8], b[9])
	p3 := unpack13Pair3(b[9], b[10], b[11], b[12])
	t[0] = p0 % 65536
	t[1] = p0 / 65536
	t[2] = p1 % 65536
	t[3] = p1 / 65536
	t[4] = p2 % 65536
	t[5] = p2 / 65536
	t[6] = p3 % 65536
	t[7] = p3 / 65536
}

/*@
requires (eta == 2 && len(dst) == 96) || (eta == 4 && len(dst) == 128)
requires acc(a, 1/8) && forall k int :: 0 <= k && k < len(dst) ==> acc(&dst[k])
ensures  acc(a, 1/8) && forall k int :: 0 <= k && k < len(dst) ==> acc(&dst[k])
@*/

func packEta(dst []byte, a *poly, eta int32) {
	if eta == 4 {
		if len(dst) < 128 {
			return
		}
		//@ invariant 0 <= i && i <= 128 && acc(a, 1/8)
		//@ invariant forall k int :: 0 <= k && k < len(dst) ==> acc(&dst[k])
		for i := 0; i < 128; {
			t0 := byte(eta - a[2*i])   //nolint:gosec // [0, 8]
			t1 := byte(eta - a[2*i+1]) //nolint:gosec // [0, 8]
			dst[i] = t0 | (t1 << 4)
			i++
		}
		return
	}
	if len(dst) < 96 {
		return
	}
	//@ invariant 0 <= i && i <= 32 && acc(a, 1/8)
	//@ invariant forall k int :: 0 <= k && k < len(dst) ==> acc(&dst[k])
	for i := 0; i < 32; {
		var t [8]byte
		//@ invariant 0 <= j && j <= 8 && acc(a, 1/8)
		for j := 0; j < 8; {
			t[j] = byte(eta - a[8*i+j]) //nolint:gosec // [0, 4]
			j++
		}
		off := 3 * i
		dst[off] = t[0] | (t[1] << 3) | (t[2] << 6)
		dst[off+1] = (t[2] >> 2) | (t[3] << 1) | (t[4] << 4) | (t[5] << 7)
		dst[off+2] = (t[5] >> 1) | (t[6] << 2) | (t[7] << 5)
		i++
	}
}

/*@
requires (eta == 2 && len(src) == 96) || (eta == 4 && len(src) == 128)
requires acc(dst) && forall k int :: 0 <= k && k < len(src) ==> acc(&src[k], 1/8)
ensures  acc(dst) && forall k int :: 0 <= k && k < len(src) ==> acc(&src[k], 1/8)
ensures  ok ==> forall i int :: 0 <= i && i < 256 ==> -eta <= dst[i] && dst[i] <= eta
@*/

func unpackEta(dst *poly, src []byte, eta int32) (ok bool) {
	if eta == 4 {
		return unpackEta4(dst, src)
	}
	return unpackEta2(dst, src)
}

/*@
requires acc(dst) && len(src) == 128
requires forall k int :: 0 <= k && k < len(src) ==> acc(&src[k], 1/8)
ensures  acc(dst) && forall k int :: 0 <= k && k < len(src) ==> acc(&src[k], 1/8)
ensures  ok ==> forall i int :: 0 <= i && i < 256 ==> -4 <= dst[i] && dst[i] <= 4
@*/

func unpackEta4(dst *poly, src []byte) (ok bool) {
	if len(src) < 128 {
		return false
	}
	//@ invariant 0 <= i && i <= 128 && acc(dst)
	//@ invariant forall k int :: 0 <= k && k < len(src) ==> acc(&src[k], 1/8)
	//@ invariant forall n int :: 0 <= n && n < 2*i ==> -4 <= dst[n] && dst[n] <= 4
	for i := 0; i < 128; {
		lo, hi := unpackNibbles(src[i])
		t0, t1 := int32(lo), int32(hi)
		if t0 > 8 || t1 > 8 {
			return false
		}
		dst[2*i] = 4 - t0
		dst[2*i+1] = 4 - t1
		i++
	}
	return true
}

/*@
requires acc(dst) && len(src) == 96
requires forall k int :: 0 <= k && k < len(src) ==> acc(&src[k], 1/8)
ensures  acc(dst) && forall k int :: 0 <= k && k < len(src) ==> acc(&src[k], 1/8)
ensures  ok ==> forall i int :: 0 <= i && i < 256 ==> -2 <= dst[i] && dst[i] <= 2
@*/

func unpackEta2(dst *poly, src []byte) (ok bool) {
	if len(src) < 96 {
		return false
	}
	//@ invariant 0 <= i && i <= 32 && acc(dst)
	//@ invariant forall k int :: 0 <= k && k < len(src) ==> acc(&src[k], 1/8)
	//@ invariant forall n int :: 0 <= n && n < 8*i ==> -2 <= dst[n] && dst[n] <= 2
	for i := 0; i < 32; {
		off := 3 * i
		b0, b1, b2 := src[off], src[off+1], src[off+2]
		p0 := unpackEta2Pair0(b0)
		p1 := unpackEta2Pair1(b0, b1)
		p2 := unpackEta2Pair2(b1, b2)
		p3 := unpackEta2Pair3(b2)
		t := [8]int32{
			int32(p0 % 256), int32(p0 / 256),
			int32(p1 % 256), int32(p1 / 256),
			int32(p2 % 256), int32(p2 / 256),
			int32(p3 % 256), int32(p3 / 256),
		}
		//@ invariant 0 <= j && j <= 8 && acc(dst)
		//@ invariant forall k int :: 0 <= k && k < len(src) ==> acc(&src[k], 1/8)
		//@ invariant forall m int :: 0 <= m && m < 8 ==> 0 <= t[m] && t[m] < 8
		//@ invariant forall n int :: 0 <= n && n < 8*i+j ==> -2 <= dst[n] && dst[n] <= 2
		for j := 0; j < 8; {
			if t[j] > 4 {
				return false
			}
			dst[8*i+j] = 2 - t[j]
			j++
		}
		i++
	}
	return true
}

/*@
requires (gamma1 == 131072 && len(dst) == 576) || (gamma1 == 524288 && len(dst) == 640)
requires acc(a, 1/8) && forall k int :: 0 <= k && k < len(dst) ==> acc(&dst[k])
ensures  acc(a, 1/8) && forall k int :: 0 <= k && k < len(dst) ==> acc(&dst[k])
@*/

func packZ(dst []byte, a *poly, gamma1 int32) {
	if gamma1 == 131072 {
		packZ18(dst, a)
		return
	}
	packZ20(dst, a)
}

/*@
requires len(dst) == 576 && acc(a, 1/8)
requires forall k int :: 0 <= k && k < len(dst) ==> acc(&dst[k])
ensures  acc(a, 1/8) && forall k int :: 0 <= k && k < len(dst) ==> acc(&dst[k])
@*/

func packZ18(dst []byte, a *poly) {
	if len(dst) < 576 {
		return
	}
	//@ invariant 0 <= i && i <= 64 && acc(a, 1/8)
	//@ invariant forall k int :: 0 <= k && k < len(dst) ==> acc(&dst[k])
	for i := 0; i < 64; {
		t0 := uint32(packZ18Gamma1 - a[4*i])   //nolint:gosec // 18-bit unsigned
		t1 := uint32(packZ18Gamma1 - a[4*i+1]) //nolint:gosec // 18-bit unsigned
		t2 := uint32(packZ18Gamma1 - a[4*i+2]) //nolint:gosec // 18-bit unsigned
		t3 := uint32(packZ18Gamma1 - a[4*i+3]) //nolint:gosec // 18-bit unsigned
		off := 9 * i
		dst[off] = byte(t0 & 0xFF)
		dst[off+1] = byte((t0 >> 8) & 0xFF)
		dst[off+2] = byte(((t0 >> 16) | (t1 << 2)) & 0xFF)
		dst[off+3] = byte((t1 >> 6) & 0xFF)
		dst[off+4] = byte(((t1 >> 14) | (t2 << 4)) & 0xFF)
		dst[off+5] = byte((t2 >> 4) & 0xFF)
		dst[off+6] = byte(((t2 >> 12) | (t3 << 6)) & 0xFF)
		dst[off+7] = byte((t3 >> 2) & 0xFF)
		dst[off+8] = byte((t3 >> 10) & 0xFF)
		i++
	}
}

/*@
requires len(dst) == 640 && acc(a, 1/8)
requires forall k int :: 0 <= k && k < len(dst) ==> acc(&dst[k])
ensures  acc(a, 1/8) && forall k int :: 0 <= k && k < len(dst) ==> acc(&dst[k])
@*/

func packZ20(dst []byte, a *poly) {
	if len(dst) < 640 {
		return
	}
	//@ invariant 0 <= i && i <= 128 && acc(a, 1/8)
	//@ invariant forall k int :: 0 <= k && k < len(dst) ==> acc(&dst[k])
	for i := 0; i < 128; {
		t0 := uint32(packZ20Gamma1 - a[2*i])   //nolint:gosec // 20-bit unsigned
		t1 := uint32(packZ20Gamma1 - a[2*i+1]) //nolint:gosec // 20-bit unsigned
		off := 5 * i
		dst[off] = byte(t0 & 0xFF)
		dst[off+1] = byte((t0 >> 8) & 0xFF)
		dst[off+2] = byte(((t0 >> 16) | (t1 << 4)) & 0xFF)
		dst[off+3] = byte((t1 >> 4) & 0xFF)
		dst[off+4] = byte((t1 >> 12) & 0xFF)
		i++
	}
}

/*@
requires (gamma1 == 131072 && len(src) == 576) || (gamma1 == 524288 && len(src) == 640)
requires acc(dst) && forall k int :: 0 <= k && k < len(src) ==> acc(&src[k], 1/8)
ensures  acc(dst) && forall k int :: 0 <= k && k < len(src) ==> acc(&src[k], 1/8)
ensures  forall i int :: 0 <= i && i < 256 ==> -gamma1 < dst[i] && dst[i] <= gamma1
@*/

func unpackZ(dst *poly, src []byte, gamma1 int32) {
	if gamma1 == 131072 {
		unpackZ18(dst, src)
		return
	}
	unpackZ20(dst, src)
}

/*@
requires acc(dst) && len(src) == 576
requires forall k int :: 0 <= k && k < len(src) ==> acc(&src[k], 1/8)
ensures  acc(dst) && forall k int :: 0 <= k && k < len(src) ==> acc(&src[k], 1/8)
ensures  forall i int :: 0 <= i && i < 256 ==> -131072 < dst[i] && dst[i] <= 131072
@*/

func unpackZ18(dst *poly, src []byte) {
	if len(src) < 576 {
		return
	}
	//@ invariant 0 <= i && i <= 64 && acc(dst)
	//@ invariant forall k int :: 0 <= k && k < len(src) ==> acc(&src[k], 1/8)
	//@ invariant forall n int :: 0 <= n && n < 4*i ==> -131072 < dst[n] && dst[n] <= 131072
	for i := 0; i < 64; {
		off := 9 * i
		t0 := unpackZ18Lane0(src[off], src[off+1], src[off+2])
		t1 := unpackZ18Lane1(src[off+2], src[off+3], src[off+4])
		t2 := unpackZ18Lane2(src[off+4], src[off+5], src[off+6])
		t3 := unpackZ18Lane3(src[off+6], src[off+7], src[off+8])
		dst[4*i] = packZ18Gamma1 - int32(t0)   //nolint:gosec // 18-bit unsigned < 2^18
		dst[4*i+1] = packZ18Gamma1 - int32(t1) //nolint:gosec // 18-bit unsigned < 2^18
		dst[4*i+2] = packZ18Gamma1 - int32(t2) //nolint:gosec // 18-bit unsigned < 2^18
		dst[4*i+3] = packZ18Gamma1 - int32(t3) //nolint:gosec // 18-bit unsigned < 2^18
		i++
	}
}

/*@
requires acc(dst) && len(src) == 640
requires forall k int :: 0 <= k && k < len(src) ==> acc(&src[k], 1/8)
ensures  acc(dst) && forall k int :: 0 <= k && k < len(src) ==> acc(&src[k], 1/8)
ensures  forall i int :: 0 <= i && i < 256 ==> -524288 < dst[i] && dst[i] <= 524288
@*/

func unpackZ20(dst *poly, src []byte) {
	if len(src) < 640 {
		return
	}
	//@ invariant 0 <= i && i <= 128 && acc(dst)
	//@ invariant forall k int :: 0 <= k && k < len(src) ==> acc(&src[k], 1/8)
	//@ invariant forall n int :: 0 <= n && n < 2*i ==> -524288 < dst[n] && dst[n] <= 524288
	for i := 0; i < 128; {
		off := 5 * i
		t0 := unpackZ20Lane0(src[off], src[off+1], src[off+2])
		t1 := unpackZ20Lane1(src[off+2], src[off+3], src[off+4])
		dst[2*i] = packZ20Gamma1 - int32(t0)   //nolint:gosec // 20-bit unsigned < 2^20
		dst[2*i+1] = packZ20Gamma1 - int32(t1) //nolint:gosec // 20-bit unsigned < 2^20
		i++
	}
}

/*@
requires (gamma2 == 95232 && len(dst) == 192) || (gamma2 == 261888 && len(dst) == 128)
requires acc(a, 1/8) && forall k int :: 0 <= k && k < len(dst) ==> acc(&dst[k])
ensures  acc(a, 1/8) && forall k int :: 0 <= k && k < len(dst) ==> acc(&dst[k])
@*/

func packW1(dst []byte, a *[256]uint32, gamma2 int32) {
	if gamma2 == 95232 {
		if len(dst) < 192 {
			return
		}
		//@ invariant 0 <= i && i <= 64 && acc(a, 1/8)
		//@ invariant forall k int :: 0 <= k && k < len(dst) ==> acc(&dst[k])
		for i := 0; i < 64; {
			c0, c1, c2, c3 := byte(a[4*i]&0x3F), byte(a[4*i+1]&0x3F), byte(a[4*i+2]&0x3F), byte(a[4*i+3]&0x3F)
			off := 3 * i
			dst[off] = c0 | (c1 << 6)
			dst[off+1] = (c1 >> 2) | (c2 << 4)
			dst[off+2] = (c2 >> 4) | (c3 << 2)
			i++
		}
		return
	}
	if len(dst) < 128 {
		return
	}
	//@ invariant 0 <= i && i <= 128 && acc(a, 1/8)
	//@ invariant forall k int :: 0 <= k && k < len(dst) ==> acc(&dst[k])
	for i := 0; i < 128; {
		dst[i] = byte(a[2*i]&0x0F) | (byte(a[2*i+1]&0x0F) << 4)
		i++
	}
}

/*@
pure
decreases
@*/

func validHintBounds(k, omega, bufLen int) bool {
	return k >= 0 && k <= maxK && omega >= 0 && omega <= 128 && bufLen >= omega+k
}

/*@
requires acc(h, 1/8) && 0 <= idx && 0 <= omega && omega <= len(dst)
requires forall m int :: 0 <= m && m < len(dst) ==> acc(&dst[m])
ensures  acc(h, 1/8) && idx <= nextIdx && (idx <= omega ==> nextIdx <= omega)
ensures  forall m int :: 0 <= m && m < len(dst) ==> acc(&dst[m])
@*/

func packPolyHints(dst []byte, h *[256]uint8, idx, omega int) (nextIdx int) {
	cur := idx
	//@ invariant 0 <= j && j <= 256 && acc(h, 1/8) && idx <= cur && (idx <= omega ==> cur <= omega)
	//@ invariant forall m int :: 0 <= m && m < len(dst) ==> acc(&dst[m])
	for j := 0; j < 256; {
		if h[j] != 0 && cur >= 0 && cur < omega && cur < len(dst) {
			dst[cur] = byte(j)
			cur++
		}
		j++
	}
	return cur
}

/*@
requires 0 < k && k <= maxK && omega >= 0 && len(dst) == omega+k
requires acc(h, 1/8) && forall idx int :: 0 <= idx && idx < len(dst) ==> acc(&dst[idx])
ensures  acc(h, 1/8) && forall idx int :: 0 <= idx && idx < len(dst) ==> acc(&dst[idx])
@*/

func packHints(dst []byte, h *[maxK][256]uint8, k, omega int) {
	if !validHintBounds(k, omega, len(dst)) || omega > len(dst) {
		return
	}
	//@ invariant 0 <= i && i <= omega+k && acc(h, 1/8)
	//@ invariant forall m int :: 0 <= m && m < len(dst) ==> acc(&dst[m])
	for i := 0; i < omega+k && i < len(dst); {
		dst[i] = 0
		i++
	}
	idx := 0
	//@ invariant 0 <= i && i <= k && 0 <= idx && idx <= omega && acc(h, 1/8)
	//@ invariant forall m int :: 0 <= m && m < len(dst) ==> acc(&dst[m])
	for i := 0; i < k && i < maxK; {
		idx = packPolyHints(dst, &h[i], idx, omega)
		if omega+i < len(dst) {
			dst[omega+i] = byte(idx) //nolint:gosec // idx <= omega <= 128
		}
		i++
	}
}

/*@
requires acc(dst) && forall n int :: 0 <= n && n < 256 ==> 0 <= dst[n] && dst[n] <= 1
requires forall m int :: 0 <= m && m < len(src) ==> acc(&src[m], 1/8)
ensures  acc(dst) && forall n int :: 0 <= n && n < 256 ==> 0 <= dst[n] && dst[n] <= 1
ensures  forall m int :: 0 <= m && m < len(src) ==> acc(&src[m], 1/8)
ensures  ok ==> (0 <= int(span[0]) && int(span[0]) <= int(span[1]) && int(span[1]) <= int(span[2]))
@*/

func unpackPolyHintStep(dst *[256]uint8, src []byte, span [3]uint16) (ok bool) {
	idx, end, omega := int(span[0]), int(span[1]), int(span[2])
	if idx < 0 || end < idx || end > omega || end > len(src) {
		return false
	}
	return unpackPolyHintSlice(dst, sliceRange(src, idx, end))
}

// unpackHints strictly enforces FIPS 204 Algorithm 21: monotonic counts <= omega,
// strictly increasing indices per polynomial, and zero trailing padding bytes.
/*@
requires 0 < k && k <= maxK && omega >= 0 && len(src) == omega+k
requires acc(h) && forall idx int :: 0 <= idx && idx < len(src) ==> acc(&src[idx], 1/8)
requires forall i int, n int :: 0 <= i && i < k && 0 <= n && n < 256 ==> h[i][n] == 0
ensures  acc(h) && forall idx int :: 0 <= idx && idx < len(src) ==> acc(&src[idx], 1/8)
ensures  ok ==> forall i int, n int :: 0 <= i && i < k && 0 <= n && n < 256 ==> 0 <= h[i][n] && h[i][n] <= 1
@*/

func unpackHints(h *[maxK][256]uint8, src []byte, k, omega int) (ok bool) {
	if !validHintBounds(k, omega, len(src)) || len(src) != omega+k {
		return false
	}
	tail := sliceRange(src, omega, len(src))
	if len(tail) < k || k > maxK {
		return false
	}
	idx := 0
	//@ invariant 0 <= i && i <= k && 0 <= idx && idx <= omega && acc(h)
	//@ invariant forall m int :: 0 <= m && m < len(src) ==> acc(&src[m], 1/8)
	//@ invariant forall r int, n int :: 0 <= r && r < k && 0 <= n && n < 256 ==> 0 <= h[r][n] && h[r][n] <= 1
	for i := 0; i < k; {
		end := int(tail[i])
		if !unpackPolyHintStep(&h[i], src, [3]uint16{uint16(idx), uint16(end), uint16(omega)}) { //nolint:gosec // <= 255
			return false
		}
		idx = end
		i++
	}
	return allZeroBytes(sliceRange(src, idx, omega))
}

/*@
requires acc(dst) && forall n int :: 0 <= n && n < 256 ==> 0 <= dst[n] && dst[n] <= 1
requires forall m int :: 0 <= m && m < len(indices) ==> acc(&indices[m], 1/8)
ensures  acc(dst) && forall n int :: 0 <= n && n < 256 ==> 0 <= dst[n] && dst[n] <= 1
ensures  forall m int :: 0 <= m && m < len(indices) ==> acc(&indices[m], 1/8)
@*/

func unpackPolyHintSlice(dst *[256]uint8, indices []byte) (ok bool) {
	//@ invariant 0 <= j && j <= len(indices) && acc(dst)
	//@ invariant forall n int :: 0 <= n && n < 256 ==> 0 <= dst[n] && dst[n] <= 1
	//@ invariant forall m int :: 0 <= m && m < len(indices) ==> acc(&indices[m], 1/8)
	for j := 0; j < len(indices); {
		pos := indices[j]
		posInt := int(pos)
		if posInt < 0 || posInt >= 256 || (j > 0 && pos <= indices[j-1]) {
			return false
		}
		dst[posInt] = 1
		j++
	}
	return true
}

/*@
requires forall m int :: 0 <= m && m < len(b) ==> acc(&b[m], 1/8)
ensures  forall m int :: 0 <= m && m < len(b) ==> acc(&b[m], 1/8)
@*/

func allZeroBytes(b []byte) (ok bool) {
	//@ invariant 0 <= i && i <= len(b)
	//@ invariant forall m int :: 0 <= m && m < len(b) ==> acc(&b[m], 1/8)
	for i := 0; i < len(b); {
		if b[i] != 0 {
			return false
		}
		i++
	}
	return true
}
