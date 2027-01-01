package drbg

import (
	"crypto"
	"crypto/sha256"
	"crypto/sha512"
	"encoding/binary"

	"gosuda.org/pqc"
)

// SP 800-90A Rev. 1 §10.1.1.2.
func (s *generatorState) hashInstantiate(material []byte) {
	p := s.profile
	hashDF(p.hash(), s.v[:p.hashSeedSize()], material)
	s.hashConstant()
}

// SP 800-90A Rev. 1 §10.1.1.3.
func (s *generatorState) hashReseed(entropy []byte) {
	p := s.profile
	v := s.v[:p.hashSeedSize()]
	var buf [1 + maxHashSeed + 32]byte
	buf[0] = 1
	copy(buf[1:], v)
	copy(buf[1+len(v):], entropy)
	hashDF(p.hash(), v, buf[:1+len(v)+len(entropy)])
	pqc.ClearBytes(buf[:])
	s.hashConstant()
}

func (s *generatorState) hashConstant() {
	p := s.profile
	n := p.hashSeedSize()
	var buf [1 + maxHashSeed]byte
	copy(buf[1:], s.v[:n]) // C = Hash_df(0x00 || V, seedlen)
	hashDF(p.hash(), s.c[:n], buf[:1+n])
	pqc.ClearBytes(buf[:])
}

// SP 800-90A Rev. 1 §10.1.1.4, without additional input.
func (s *generatorState) hashGenerate(dst []byte) {
	p := s.profile
	h := p.hash()
	n := p.hashSeedSize()
	v := s.v[:n]
	var data [1 + maxHashSeed]byte
	copy(data[1:], v)
	for len(dst) != 0 {
		out := min(len(dst), h.Size())
		digest(h, dst[:out], data[1:1+n])
		dst = dst[out:]
		if len(dst) != 0 {
			increment(data[1 : 1+n])
		}
	}

	data[0] = 3
	copy(data[1:], v)
	var sum [sha512.Size]byte
	digest(h, sum[:h.Size()], data[:1+n])
	add(v, sum[:h.Size()])
	add(v, s.c[:n])
	var counter [8]byte
	binary.BigEndian.PutUint64(counter[:], s.counter)
	add(v, counter[:])
	pqc.ClearBytes(sum[:])
	pqc.ClearBytes(data[:])
}

// hashDF expands material using SP 800-90A Rev. 1 §10.3.1.
func hashDF(h crypto.Hash, dst, material []byte) {
	var msg [5 + 1 + maxHashSeed + 32]byte
	msg[0] = 1
	binary.BigEndian.PutUint32(msg[1:5], uint32(len(dst)*8))
	copy(msg[5:], material)
	for len(dst) != 0 {
		n := min(len(dst), h.Size())
		digest(h, dst[:n], msg[:5+len(material)])
		dst = dst[n:]
		msg[0]++
	}
	pqc.ClearBytes(msg[:])
}

func digest(h crypto.Hash, dst, msg []byte) {
	switch h {
	case crypto.SHA256:
		sum := sha256.Sum256(msg)
		copy(dst, sum[:])
		pqc.ClearBytes(sum[:])
	case crypto.SHA384:
		sum := sha512.Sum384(msg)
		copy(dst, sum[:])
		pqc.ClearBytes(sum[:])
	case crypto.SHA512:
		sum := sha512.Sum512(msg)
		copy(dst, sum[:])
		pqc.ClearBytes(sum[:])
	}
}

// add computes dst += x modulo 2^(8*len(dst)) on big-endian integers.
// It always traverses the full destination, regardless of the carry.
func add(dst, x []byte) {
	var carry uint16
	offset := len(dst) - len(x)
	for i := len(dst) - 1; i >= offset; i-- {
		carry += uint16(dst[i]) + uint16(x[i-offset])
		dst[i] = byte(carry)
		carry >>= 8
	}
	for i := offset - 1; i >= 0; i-- {
		carry += uint16(dst[i])
		dst[i] = byte(carry)
		carry >>= 8
	}
}

func increment(v []byte) {
	carry := uint16(1)
	for i := len(v) - 1; i >= 0; i-- {
		carry += uint16(v[i])
		v[i] = byte(carry)
		carry >>= 8
	}
}
