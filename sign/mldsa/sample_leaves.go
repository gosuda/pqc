package mldsa

// Single-block, single-scalar-return bitwise leaves for FIPS 204 ML-DSA sampling,
// verified post-emission against Layer 0 Lean 4 specs by tools/pqctv
// (verify/pqctv_root_bitops.yml).

func unpackNibblesPacked(b uint8) uint16 {
	return uint16(b&0x0F) | (uint16(b>>4) << 8)
}

func lowBitU64(x uint64) uint64 {
	return x & 1
}
