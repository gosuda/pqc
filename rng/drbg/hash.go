package drbg

import (
	"crypto/sha256"
	"crypto/sha512"
	"encoding/binary"

	"gosuda.org/pqc"
)

// SP 800-90A Rev. 1 §10.1.1.2.
func (s *generatorState) hashInstantiate(material []byte) {
	p := s.profile
	p.hashDF(&s.v, material)
	s.hashConstant()
}

// SP 800-90A Rev. 1 §10.1.1.3.
func (s *generatorState) hashReseed(entropy []byte) {
	p := s.profile
	v := s.v[:p.hashSeedSize()]
	var buf [1 + maxHashSeed + 32]byte
	buf[0] = 1
	material := append(buf[:1], v...)
	material = append(material, entropy...)
	p.hashDF(&s.v, material)
	pqc.ClearBytes(material)
	s.hashConstant()
}

func (s *generatorState) hashConstant() {
	p := s.profile
	n := p.hashSeedSize()
	var buf [1 + maxHashSeed]byte
	copy(buf[1:], s.v[:n]) // C = Hash_df(0x00 || V, seedlen)
	p.hashDF(&s.c, buf[:1+n])
	pqc.ClearBytes(buf[:])
}

// SP 800-90A Rev. 1 §10.1.1.4, without additional input.
func (s *generatorState) hashGenerate(dst []byte) {
	p := s.profile
	h := p.hash()
	size := h.size()
	n := p.hashSeedSize()
	v := s.v[:n]
	var data [1 + maxHashSeed]byte
	copy(data[1:], v)
	for len(dst) != 0 {
		dst = digest(h, dst, data[1:1+n])
		if len(dst) != 0 {
			increment(data[1 : 1+n])
		}
	}

	data[0] = 3
	copy(data[1:], v)
	var sum [sha512.Size]byte
	digest(h, sum[:size], data[:1+n])
	add(v, sum[:size])
	add(v, s.c[:n])
	var counter [8]byte
	binary.BigEndian.PutUint64(counter[:], s.counter)
	add(v, counter[:])
	pqc.ClearBytes(sum[:])
	pqc.ClearBytes(data[:])
}

// hashDF expands material using SP 800-90A Rev. 1 §10.3.1.
func (p Profile) hashDF(out *[maxHashSeed]byte, material []byte) {
	h := p.hash()
	seedSize := p.hashSeedSize()
	dst := out[:seedSize]
	var msg [5 + 1 + maxHashSeed + 32]byte
	msg[0] = 1
	binary.BigEndian.PutUint32(msg[1:5], seedSize*8)
	input := append(msg[:5], material...)
	for len(dst) != 0 {
		dst = digest(h, dst, input)
		input[0]++
	}
	pqc.ClearBytes(input)
}

// digest writes one digest (truncated if necessary) and returns the remaining
// output slice.
func digest(h hashAlgorithm, dst, msg []byte) []byte {
	switch h {
	case sha256Algorithm:
		sum := sha256.Sum256(msg)
		dst = dst[copy(dst, sum[:]):]
		pqc.ClearBytes(sum[:])
	case sha384Algorithm:
		sum := sha512.Sum384(msg)
		dst = dst[copy(dst, sum[:]):]
		pqc.ClearBytes(sum[:])
	case sha512Algorithm:
		sum := sha512.Sum512(msg)
		dst = dst[copy(dst, sum[:]):]
		pqc.ClearBytes(sum[:])
	}
	return dst
}

// add computes dst += x modulo 2^(8*len(dst)) on big-endian integers.
// It always traverses the full destination, regardless of the carry.
func add(dst, x []byte) {
	var carry uint16
	for len(dst) != 0 && len(x) != 0 {
		i, j := len(dst)-1, len(x)-1
		carry += uint16(dst[i]) + uint16(x[j])
		dst[i] = byte(carry & 0xff)
		carry >>= 8
		dst, x = dst[:i], x[:j]
	}
	for i := len(dst) - 1; i >= 0; i-- {
		carry += uint16(dst[i])
		dst[i] = byte(carry & 0xff)
		carry >>= 8
	}
}

func increment(v []byte) {
	carry := uint16(1)
	for i := len(v) - 1; i >= 0; i-- {
		carry += uint16(v[i])
		v[i] = byte(carry & 0xff)
		carry >>= 8
	}
}
