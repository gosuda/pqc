package mlkem

// Single-block, single-scalar-return bitwise leaves for FIPS 203 ML-KEM
// decompression and sampling, verified post-emission against Layer 0 Lean 4
// specs by tools/pqctv (verify/pqctv_root_bitops.yml).

func extractBitU32(b, j uint8) uint8 {
	m4 := uint8(0) - ((j >> 2) & 1)
	b = (b & ^m4) | ((b >> 4) & m4)
	m2 := uint8(0) - ((j >> 1) & 1)
	b = (b & ^m2) | ((b >> 2) & m2)
	m1 := uint8(0) - (j & 1)
	b = (b & ^m1) | ((b >> 1) & m1)
	return b & 1
}

func unpack4PairPacked(b uint8) uint16 {
	return uint16(b&0x0F) | (uint16(b>>4) << 8)
}

func unpack10PairLo(b0, b1, b2 uint8) uint32 {
	c0 := (uint32(b0) | (uint32(b1) << 8)) & 1023
	c1 := ((uint32(b1) >> 2) | (uint32(b2) << 6)) & 1023
	return c0 | (c1 << 16)
}

func unpack10PairHi(b2, b3, b4 uint8) uint32 {
	c2 := ((uint32(b2) >> 4) | (uint32(b3) << 4)) & 1023
	c3 := ((uint32(b3) >> 6) | (uint32(b4) << 2)) & 1023
	return c2 | (c3 << 16)
}

func unpack11Pair0(b0, b1, b2 uint8) uint32 {
	c0 := (uint32(b0) | (uint32(b1) << 8)) & 2047
	c1 := ((uint32(b1) >> 3) | (uint32(b2) << 5)) & 2047
	return c0 | (c1 << 16)
}

func unpack11Pair1(b2, b3, b4, b5 uint8) uint32 {
	c2 := ((uint32(b2) >> 6) | (uint32(b3) << 2) | (uint32(b4) << 10)) & 2047
	c3 := ((uint32(b4) >> 1) | (uint32(b5) << 7)) & 2047
	return c2 | (c3 << 16)
}

func unpack11Pair2(b5, b6, b7, b8 uint8) uint32 {
	c4 := ((uint32(b5) >> 4) | (uint32(b6) << 4)) & 2047
	c5 := ((uint32(b6) >> 7) | (uint32(b7) << 1) | (uint32(b8) << 9)) & 2047
	return c4 | (c5 << 16)
}

func unpack11Pair3(b8, b9, b10 uint8) uint32 {
	c6 := ((uint32(b8) >> 2) | (uint32(b9) << 6)) & 2047
	c7 := ((uint32(b9) >> 5) | (uint32(b10) << 3)) & 2047
	return c6 | (c7 << 16)
}

func unpack5Pair0(b0, b1 uint8) uint16 {
	c0 := uint16(b0 & 31)
	c1 := ((uint16(b0) >> 5) | (uint16(b1) << 3)) & 31
	return c0 | (c1 << 8)
}

func unpack5Pair1(b1, b2 uint8) uint16 {
	c2 := uint16((b1 >> 2) & 31)
	c3 := ((uint16(b1) >> 7) | (uint16(b2) << 1)) & 31
	return c2 | (c3 << 8)
}

func unpack5Pair2(b2, b3 uint8) uint16 {
	c4 := ((uint16(b2) >> 4) | (uint16(b3) << 4)) & 31
	c5 := uint16((b3 >> 1) & 31)
	return c4 | (c5 << 8)
}

func unpack5Pair3(b3, b4 uint8) uint16 {
	c6 := ((uint16(b3) >> 6) | (uint16(b4) << 2)) & 31
	c7 := uint16(b4 >> 3)
	return c6 | (c7 << 8)
}
