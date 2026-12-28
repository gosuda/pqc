package mldsa

// Layer 1 Gobra-verified bit-extraction wrapper for FIPS 204 ML-DSA sampling,
// delegating bitwise extraction to sample_leaves.go.

/*@
requires true
ensures  0 <= lo && lo < 16 && 0 <= hi && hi < 16
@*/

func unpackNibbles(b byte) (lo, hi uint8) {
	p := unpackNibblesPacked(b)
	return uint8(p % 256), uint8(p / 256) //nolint:gosec // each nibble < 16
}
