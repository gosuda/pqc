// Package voleith implements a shared VOLE-in-the-Head (GGM all-but-one vector
// commitment) and QuickSilver batch verification engine over GF(2^128), GF(2^192),
// and GF(2^256) with exact GF(2^8) subfield embeddings for experimental signatures.
package voleith

import "encoding/binary"

// Elem represents an element of GF(2^128), GF(2^192), or GF(2^256) in little-endian 64-bit limbs.
type Elem [4]uint64

// Field describes GF(2^deg) for deg in {128, 192, 256}.
type Field struct {
	deg   uint16
	words uint8
	red   uint64
	basis [8]Elem // alpha^0 .. alpha^7 where alpha is a root of x^8 + x^4 + x^3 + x + 1
}

// Field128 returns GF(2^128) mod x^128 + x^7 + x^2 + x + 1 with AES GF(2^8) embedding.
func Field128() Field {
	return Field{
		deg: 128, words: 2, red: 0x87,
		basis: [8]Elem{
			{0x0000000000000001, 0x0000000000000000},
			{0x7573da4a5f7710ed, 0x3d5bd35c94646a24},
			{0x5e2f716f4ede412f, 0xa72ec17764d7ced5},
			{0x95ed1f57f3632d4d, 0x553e92e8bc0ae9a7},
			{0x740d6c968b842acb, 0xc7bd33d0a58cf5b4},
			{0xfd8ee716e990cf14, 0x486fb01f93aa169a},
			{0x27b537f28935c282, 0xbee4e4dc44629cf6},
			{0x252b49277b1b82b4, 0x549810e11a88dea5},
		},
	}
}

// Field192 returns GF(2^192) mod x^192 + x^7 + x^2 + x + 1 with AES GF(2^8) embedding.
func Field192() Field {
	return Field{
		deg: 192, words: 3, red: 0x87,
		basis: [8]Elem{
			{0x0000000000000001, 0x0000000000000000, 0x0000000000000000},
			{0x8d85fbba272aea32, 0x1e0276b09004e2dd, 0x78dc94f8a6a26ac5},
			{0xa8b90652b50b5b32, 0x961e9e071ab0fdb3, 0x8be91e811b5f5bb2},
			{0x3ca986893ddbceb6, 0xf43fe412c8ee3893, 0x65e6dbb6def690c6},
			{0x087dacc87de91f88, 0xe0139962d46c4839, 0xe234c847f9dc8582},
			{0x9a874820a4d92297, 0x61baa0d0ec3d04db, 0x580330ee4faa0dd5},
			{0x2623e145f424c53e, 0x19d7650c073dfa06, 0x349cf21111381040},
			{0xd8d50ce28ace2bf8, 0x08168cb767debe84, 0xd67d146a4ba67045},
		},
	}
}

// Field256 returns GF(2^256) mod x^256 + x^10 + x^5 + x^2 + 1 with AES GF(2^8) embedding.
func Field256() Field {
	return Field{
		deg: 256, words: 4, red: 0x425,
		basis: [8]Elem{
			{0x0000000000000001, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000},
			{0x62f5e91034e673d6, 0x903921551988a7c4, 0xdadd7f3733a60384, 0xa7e6999d3db0958f},
			{0xa1b8d2d000b91119, 0x399e2f73eaf4e6f5, 0xfe69b04d66684eff, 0xc2bad2896d683b31},
			{0x5d389478ea1a04f1, 0x054a68e0958dee8c, 0xd4b5ea45a7575204, 0xa5617c3b8122874d},
			{0x969788420bdefee7, 0xbed68d38a0474e67, 0xdf229845f8f1e16a, 0x04c9a8cf20c95833},
			{0xa70f8840377746a4, 0x8eb79261ccf4cdcb, 0x21d69ce6e9b8f800, 0x20a0eecbcdc55d3e},
			{0xd6e322e36580550c, 0x671cb36fdc86022c, 0x0524c5cc42f65e2a, 0x9236d036be45f9f8},
			{0xcd1846abd60bac9f, 0x0cb558ca13ca8bd4, 0xd4285eabd0760590, 0x43b2e8b60146b971},
		},
	}
}

func (f Field) BytesLen() int { return int(f.words) * 8 }
func (f Field) Bits() int     { return int(f.deg) }

func (f Field) Add(a, b Elem) Elem {
	return Elem{a[0] ^ b[0], a[1] ^ b[1], a[2] ^ b[2], a[3] ^ b[3]}
}

func (f Field) FromBytes(b []byte) Elem {
	var e Elem
	w := int(f.words)
	for i := range w {
		e[i] = binary.LittleEndian.Uint64(b[i*8 : (i+1)*8])
	}
	return e
}

func (f Field) PutBytes(dst []byte, e Elem) {
	w := int(f.words)
	for i := range w {
		binary.LittleEndian.PutUint64(dst[i*8:(i+1)*8], e[i])
	}
}

func (f Field) Mul(a, b Elem) Elem {
	var res Elem
	x := a
	deg := int(f.deg)
	w := int(f.words)
	for i := range deg {
		bit := (b[i>>6] >> uint(i&63)) & 1
		mask := -bit
		res[0] ^= x[0] & mask
		res[1] ^= x[1] & mask
		res[2] ^= x[2] & mask
		res[3] ^= x[3] & mask

		top := (x[w-1] >> 63) & 1
		x = shiftLeft1(x, w)
		x[0] ^= f.red & (-top)
	}
	return res
}

func shiftLeft1(x Elem, words int) Elem {
	var out Elem
	var carry uint64
	for i := range words {
		out[i] = (x[i] << 1) | carry
		carry = x[i] >> 63
	}
	return out
}

// EmbedByte maps a byte in AES GF(2^8) into GF(2^deg) via the exact subfield homomorphism.
func (f Field) EmbedByte(b byte) Elem {
	var out Elem
	for i := range 8 {
		mask := -uint64((b >> i) & 1)
		out[0] ^= f.basis[i][0] & mask
		out[1] ^= f.basis[i][1] & mask
		out[2] ^= f.basis[i][2] & mask
		out[3] ^= f.basis[i][3] & mask
	}
	return out
}

// LiftBits lifts 8 VOLE bit-tags (little-endian bits 0..7) into a single GF(2^deg) element.
func (f Field) LiftBits(bitTags [8]Elem) Elem {
	var out Elem
	for i := range 8 {
		out = f.Add(out, f.Mul(bitTags[i], f.basis[i]))
	}
	return out
}

// LiftPowerBasis combines deg bit-tags using the polynomial basis 1, X, ..., X^{deg-1}.
func (f Field) LiftPowerBasis(tags []Elem) Elem {
	var out Elem
	var xPow Elem
	xPow[0] = 1
	deg := int(f.deg)
	w := int(f.words)
	for i := range deg {
		out = f.Add(out, f.Mul(tags[i], xPow))
		top := (xPow[w-1] >> 63) & 1
		xPow = shiftLeft1(xPow, w)
		xPow[0] ^= f.red & (-top)
	}
	return out
}

// GF256Mul multiplies two bytes in AES GF(2^8) mod x^8 + x^4 + x^3 + x + 1 (0x11B).
func GF256Mul(a, b byte) byte {
	var res byte
	x, y := a, b
	for range 8 {
		mask := byte(0) - (y & 1)
		res ^= x & mask
		hi := byte(0) - (x >> 7)
		x = (x << 1) ^ (0x1B & hi)
		y >>= 1
	}
	return res
}

// GF256Inv computes multiplicative inverse in AES GF(2^8) with GF256Inv(0) == 0.
func GF256Inv(a byte) byte {
	res := byte(1)
	sq := a
	for range 7 {
		sq = GF256Mul(sq, sq)
		res = GF256Mul(res, sq)
	}
	return res
}

func transposeVoleColBits(out []Elem, col []byte, word, bitOff int) {
	bitMask := uint64(1) << uint(bitOff)
	for bit := range out {
		bVal := uint64((col[bit>>3] >> uint(bit&7)) & 1)
		out[bit][word] |= (uint64(0) - bVal) & bitMask
	}
}
