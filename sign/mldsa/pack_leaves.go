package mldsa

// Single-block, single-scalar-return bitwise leaves for FIPS 204 ML-DSA
// polynomial unpacking, verified post-emission against Layer 0 Lean 4 specs
// by tools/pqctv (verify/pqctv_root_bitops.yml).

func unpackT1PairLo(b0, b1, b2 uint8) uint32 {
	c0 := (uint32(b0) | (uint32(b1) << 8)) & 0x3FF
	c1 := ((uint32(b1) >> 2) | (uint32(b2) << 6)) & 0x3FF
	return c0 | (c1 << 16)
}

func unpackT1PairHi(b2, b3, b4 uint8) uint32 {
	c2 := ((uint32(b2) >> 4) | (uint32(b3) << 4)) & 0x3FF
	c3 := ((uint32(b3) >> 6) | (uint32(b4) << 2)) & 0x3FF
	return c2 | (c3 << 16)
}

func unpack13Pair0(b0, b1, b2, b3 uint8) uint32 {
	t0 := (uint32(b0) | (uint32(b1) << 8)) & 0x1FFF
	t1 := ((uint32(b1) >> 5) | (uint32(b2) << 3) | (uint32(b3) << 11)) & 0x1FFF
	return t0 | (t1 << 16)
}

func unpack13Pair1(b3, b4, b5, b6 uint8) uint32 {
	t2 := ((uint32(b3) >> 2) | (uint32(b4) << 6)) & 0x1FFF
	t3 := ((uint32(b4) >> 7) | (uint32(b5) << 1) | (uint32(b6) << 9)) & 0x1FFF
	return t2 | (t3 << 16)
}

func unpack13Pair2(b6, b7, b8, b9 uint8) uint32 {
	t4 := ((uint32(b6) >> 4) | (uint32(b7) << 4) | (uint32(b8) << 12)) & 0x1FFF
	t5 := ((uint32(b8) >> 1) | (uint32(b9) << 7)) & 0x1FFF
	return t4 | (t5 << 16)
}

func unpack13Pair3(b9, b10, b11, b12 uint8) uint32 {
	t6 := ((uint32(b9) >> 6) | (uint32(b10) << 2) | (uint32(b11) << 10)) & 0x1FFF
	t7 := ((uint32(b11) >> 3) | (uint32(b12) << 5)) & 0x1FFF
	return t6 | (t7 << 16)
}

func unpackEta2Pair0(b0 uint8) uint16 {
	t0 := uint16(b0 & 7)
	t1 := uint16((b0 >> 3) & 7)
	return t0 | (t1 << 8)
}

func unpackEta2Pair1(b0, b1 uint8) uint16 {
	t2 := ((uint16(b0) >> 6) | (uint16(b1) << 2)) & 7
	t3 := uint16((b1 >> 1) & 7)
	return t2 | (t3 << 8)
}

func unpackEta2Pair2(b1, b2 uint8) uint16 {
	t4 := uint16((b1 >> 4) & 7)
	t5 := ((uint16(b1) >> 7) | (uint16(b2) << 1)) & 7
	return t4 | (t5 << 8)
}

func unpackEta2Pair3(b2 uint8) uint16 {
	t6 := uint16((b2 >> 2) & 7)
	t7 := uint16((b2 >> 5) & 7)
	return t6 | (t7 << 8)
}

func unpackZ18Lane0(b0, b1, b2 uint8) uint32 {
	return (uint32(b0) | (uint32(b1) << 8) | (uint32(b2) << 16)) & 0x3FFFF
}

func unpackZ18Lane1(b2, b3, b4 uint8) uint32 {
	return ((uint32(b2) >> 2) | (uint32(b3) << 6) | (uint32(b4) << 14)) & 0x3FFFF
}

func unpackZ18Lane2(b4, b5, b6 uint8) uint32 {
	return ((uint32(b4) >> 4) | (uint32(b5) << 4) | (uint32(b6) << 12)) & 0x3FFFF
}

func unpackZ18Lane3(b6, b7, b8 uint8) uint32 {
	return ((uint32(b6) >> 6) | (uint32(b7) << 2) | (uint32(b8) << 10)) & 0x3FFFF
}

func unpackZ20Lane0(b0, b1, b2 uint8) uint32 {
	return (uint32(b0) | (uint32(b1) << 8) | (uint32(b2) << 16)) & 0xFFFFF
}

func unpackZ20Lane1(b2, b3, b4 uint8) uint32 {
	return ((uint32(b2) >> 4) | (uint32(b3) << 4) | (uint32(b4) << 12)) & 0xFFFFF
}
