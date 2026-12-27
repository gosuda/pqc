package mldsa

// Bit-extraction leaves for FIPS 204 ML-DSA sampling.
// Isolated from core_verified_sample.go so Layer 1 Gobra verifies tight
// coefficient ranges without depending on uninterpreted bitwise axioms.

func unpackNibbles(b byte) (lo, hi uint8) {
	return b & 0x0F, b >> 4
}

func lowBitU64(x uint64) uint64 {
	return x & 1
}
