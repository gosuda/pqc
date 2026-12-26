package mlkem

// Bit-unpacking leaves for FIPS 203 ML-KEM polynomial decompression.
// Isolated from core_verified_codec.go so Layer 1 Gobra verifies tight
// coefficient ranges without depending on uninterpreted bitwise axioms.

func unpack10Quad(dst *[4]uint16, src []byte) {
	if len(src) < 5 {
		return
	}
	b0, b1, b2, b3, b4 := uint16(src[0]), uint16(src[1]), uint16(src[2]), uint16(src[3]), uint16(src[4])
	dst[0] = (b0 | (b1 << 8)) & 1023
	dst[1] = ((b1 >> 2) | (b2 << 6)) & 1023
	dst[2] = ((b2 >> 4) | (b3 << 4)) & 1023
	dst[3] = ((b3 >> 6) | (b4 << 2)) & 1023
}

func unpack11Block(c *[8]uint16, b []byte) {
	if len(b) < 11 {
		return
	}
	c[0] = (uint16(b[0]) | uint16(b[1])<<8) & 2047
	c[1] = ((uint16(b[1]) >> 3) | uint16(b[2])<<5) & 2047
	c[2] = ((uint16(b[2]) >> 6) | uint16(b[3])<<2 | uint16(b[4])<<10) & 2047
	c[3] = ((uint16(b[4]) >> 1) | uint16(b[5])<<7) & 2047
	c[4] = ((uint16(b[5]) >> 4) | uint16(b[6])<<4) & 2047
	c[5] = ((uint16(b[6]) >> 7) | uint16(b[7])<<1 | uint16(b[8])<<9) & 2047
	c[6] = ((uint16(b[8]) >> 2) | uint16(b[9])<<6) & 2047
	c[7] = ((uint16(b[9]) >> 5) | uint16(b[10])<<3) & 2047
}

func unpack4Pair(b byte) (c0, c1 uint8) {
	return b & 0x0F, b >> 4
}

func unpack5Block(c *[8]uint8, b []byte) {
	if len(b) < 5 {
		return
	}
	c[0] = b[0] & 31
	c[1] = ((b[0] >> 5) | (b[1] << 3)) & 31
	c[2] = (b[1] >> 2) & 31
	c[3] = ((b[1] >> 7) | (b[2] << 1)) & 31
	c[4] = ((b[2] >> 4) | (b[3] << 4)) & 31
	c[5] = (b[3] >> 1) & 31
	c[6] = ((b[3] >> 6) | (b[4] << 2)) & 31
	c[7] = b[4] >> 3
}

func extractBit(b byte, j uint) uint8 {
	return (b >> j) & 1
}
