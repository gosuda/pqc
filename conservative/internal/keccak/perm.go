package keccak

import "math/bits"

var roundConstants = [24]uint64{
	0x0000000000000001, 0x0000000000008082,
	0x800000000000808A, 0x8000000080008000,
	0x000000000000808B, 0x0000000080000001,
	0x8000000080008081, 0x8000000000008009,
	0x000000000000008A, 0x0000000000000088,
	0x0000000080008009, 0x000000008000000A,
	0x000000008000808B, 0x800000000000008B,
	0x8000000000008089, 0x8000000000008003,
	0x8000000000008002, 0x8000000000000080,
	0x000000000000800A, 0x800000008000000A,
	0x8000000080008081, 0x8000000000008080,
	0x0000000080000001, 0x8000000080008008,
}

// Permute24 applies the full 24-round Keccak-f[1600] permutation to state a.
//
//ct:strict
//go:noinline
func Permute24(a *[25]uint64) {
	for r := range 24 { // ct:public-loop
		keccakRound(a, roundConstants[r])
	}
}

//ct:strict
//go:noinline
func keccakTheta(a *[25]uint64) {
	c0 := a[0] ^ a[5] ^ a[10] ^ a[15] ^ a[20]
	c1 := a[1] ^ a[6] ^ a[11] ^ a[16] ^ a[21]
	c2 := a[2] ^ a[7] ^ a[12] ^ a[17] ^ a[22]
	c3 := a[3] ^ a[8] ^ a[13] ^ a[18] ^ a[23]
	c4 := a[4] ^ a[9] ^ a[14] ^ a[19] ^ a[24]

	d0 := c4 ^ bits.RotateLeft64(c1, 1)
	d1 := c0 ^ bits.RotateLeft64(c2, 1)
	d2 := c1 ^ bits.RotateLeft64(c3, 1)
	d3 := c2 ^ bits.RotateLeft64(c4, 1)
	d4 := c3 ^ bits.RotateLeft64(c0, 1)

	a[0] ^= d0
	a[1] ^= d1
	a[2] ^= d2
	a[3] ^= d3
	a[4] ^= d4
	a[5] ^= d0
	a[6] ^= d1
	a[7] ^= d2
	a[8] ^= d3
	a[9] ^= d4
	a[10] ^= d0
	a[11] ^= d1
	a[12] ^= d2
	a[13] ^= d3
	a[14] ^= d4
	a[15] ^= d0
	a[16] ^= d1
	a[17] ^= d2
	a[18] ^= d3
	a[19] ^= d4
	a[20] ^= d0
	a[21] ^= d1
	a[22] ^= d2
	a[23] ^= d3
	a[24] ^= d4
}

//ct:strict
//go:noinline
func keccakRound(a *[25]uint64, rc uint64) {
	keccakTheta(a)
	b0 := a[0]
	b1 := bits.RotateLeft64(a[6], 44)
	b2 := bits.RotateLeft64(a[12], 43)
	b3 := bits.RotateLeft64(a[18], 21)
	b4 := bits.RotateLeft64(a[24], 14)
	b5 := bits.RotateLeft64(a[3], 28)
	b6 := bits.RotateLeft64(a[9], 20)
	b7 := bits.RotateLeft64(a[10], 3)
	b8 := bits.RotateLeft64(a[16], 45)
	b9 := bits.RotateLeft64(a[22], 61)
	b10 := bits.RotateLeft64(a[1], 1)
	b11 := bits.RotateLeft64(a[7], 6)
	b12 := bits.RotateLeft64(a[13], 25)
	b13 := bits.RotateLeft64(a[19], 8)
	b14 := bits.RotateLeft64(a[20], 18)
	b15 := bits.RotateLeft64(a[4], 27)
	b16 := bits.RotateLeft64(a[5], 36)
	b17 := bits.RotateLeft64(a[11], 10)
	b18 := bits.RotateLeft64(a[17], 15)
	b19 := bits.RotateLeft64(a[23], 56)
	b20 := bits.RotateLeft64(a[2], 62)
	b21 := bits.RotateLeft64(a[8], 55)
	b22 := bits.RotateLeft64(a[14], 39)
	b23 := bits.RotateLeft64(a[15], 41)
	b24 := bits.RotateLeft64(a[21], 2)

	a[0], a[1], a[2], a[3], a[4] = b0^(^b1&b2)^rc, b1^(^b2&b3), b2^(^b3&b4), b3^(^b4&b0), b4^(^b0&b1)
	a[5], a[6], a[7], a[8], a[9] = b5^(^b6&b7), b6^(^b7&b8), b7^(^b8&b9), b8^(^b9&b5), b9^(^b5&b6)
	a[10], a[11], a[12], a[13], a[14] = b10^(^b11&b12), b11^(^b12&b13), b12^(^b13&b14), b13^(^b14&b10), b14^(^b10&b11)
	a[15], a[16], a[17], a[18], a[19] = b15^(^b16&b17), b16^(^b17&b18), b17^(^b18&b19), b18^(^b19&b15), b19^(^b15&b16)
	a[20], a[21], a[22], a[23], a[24] = b20^(^b21&b22), b21^(^b22&b23), b22^(^b23&b24), b23^(^b24&b20), b24^(^b20&b21)
}
