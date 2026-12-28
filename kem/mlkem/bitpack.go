package mlkem

// Layer 1 Gobra-verified bit-unpacking wrappers for FIPS 203 ML-KEM
// polynomial decompression and sampling, delegating bitwise extraction to
// Layer 2 pqctv-verified scalar leaves in bitpack_leaves.go.

/*@
requires acc(dst) && len(src) == 5
requires forall k int :: 0 <= k && k < 5 ==> acc(&src[k], 1/8)
ensures  acc(dst) && forall k int :: 0 <= k && k < 5 ==> acc(&src[k], 1/8)
ensures  forall j int :: 0 <= j && j < 4 ==> 0 <= dst[j] && dst[j] < 1024
@*/

func unpack10Quad(dst *[4]uint16, src []byte) {
	if len(src) < 5 {
		return
	}
	lo := unpack10PairLo(src[0], src[1], src[2])
	hi := unpack10PairHi(src[2], src[3], src[4])
	dst[0] = uint16(lo % 65536)
	dst[1] = uint16(lo / 65536) //nolint:gosec // lo/65536 < 1024
	dst[2] = uint16(hi % 65536)
	dst[3] = uint16(hi / 65536) //nolint:gosec // hi/65536 < 1024
}

/*@
requires acc(c) && len(b) == 11
requires forall k int :: 0 <= k && k < 11 ==> acc(&b[k], 1/8)
ensures  acc(c) && forall k int :: 0 <= k && k < 11 ==> acc(&b[k], 1/8)
ensures  forall j int :: 0 <= j && j < 8 ==> 0 <= c[j] && c[j] < 2048
@*/

func unpack11Block(c *[8]uint16, b []byte) {
	if len(b) < 11 {
		return
	}
	p0 := unpack11Pair0(b[0], b[1], b[2])
	p1 := unpack11Pair1(b[2], b[3], b[4], b[5])
	p2 := unpack11Pair2(b[5], b[6], b[7], b[8])
	p3 := unpack11Pair3(b[8], b[9], b[10])
	c[0] = uint16(p0 % 65536)
	c[1] = uint16(p0 / 65536) //nolint:gosec // p0/65536 < 2048
	c[2] = uint16(p1 % 65536)
	c[3] = uint16(p1 / 65536) //nolint:gosec // p1/65536 < 2048
	c[4] = uint16(p2 % 65536)
	c[5] = uint16(p2 / 65536) //nolint:gosec // p2/65536 < 2048
	c[6] = uint16(p3 % 65536)
	c[7] = uint16(p3 / 65536) //nolint:gosec // p3/65536 < 2048
}

/*@
requires true
ensures  0 <= c0 && c0 < 16 && 0 <= c1 && c1 < 16
@*/

func unpack4Pair(b byte) (c0, c1 uint8) {
	p := unpack4PairPacked(b)
	return uint8(p % 256), uint8(p / 256) //nolint:gosec // each nibble < 16
}

/*@
requires acc(c) && len(b) == 5
requires forall k int :: 0 <= k && k < 5 ==> acc(&b[k], 1/8)
ensures  acc(c) && forall k int :: 0 <= k && k < 5 ==> acc(&b[k], 1/8)
ensures  forall j int :: 0 <= j && j < 8 ==> 0 <= c[j] && c[j] < 32
@*/

func unpack5Block(c *[8]uint8, b []byte) {
	if len(b) < 5 {
		return
	}
	p0 := unpack5Pair0(b[0], b[1])
	p1 := unpack5Pair1(b[1], b[2])
	p2 := unpack5Pair2(b[2], b[3])
	p3 := unpack5Pair3(b[3], b[4])
	c[0] = uint8(p0 % 256)
	c[1] = uint8(p0 / 256) //nolint:gosec // p0/256 < 32
	c[2] = uint8(p1 % 256)
	c[3] = uint8(p1 / 256) //nolint:gosec // p1/256 < 32
	c[4] = uint8(p2 % 256)
	c[5] = uint8(p2 / 256) //nolint:gosec // p2/256 < 32
	c[6] = uint8(p3 % 256)
	c[7] = uint8(p3 / 256) //nolint:gosec // p3/256 < 32
}

/*@
pure
requires 0 <= j && j < 8
ensures  bit == 0 || bit == 1
decreases
@*/

func extractBit(b byte, j uint) (bit uint8) {
	return extractBitU32(b, uint8(j%8))
}
