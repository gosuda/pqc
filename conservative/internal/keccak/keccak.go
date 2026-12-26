package keccak

import (
	"encoding/binary"
	"runtime"
)

const (
	// RateSHA3256 is the sponge rate in bytes for SHA3-256.
	RateSHA3256 = 136
	// RateSHA3512 is the sponge rate in bytes for SHA3-512.
	RateSHA3512 = 72
	// RateSHAKE128 is the sponge rate in bytes for SHAKE128.
	RateSHAKE128 = 168
	// RateSHAKE256 is the sponge rate in bytes for SHAKE256.
	RateSHAKE256 = 136

	dsSHA3  uint8 = 0x06
	dsSHAKE uint8 = 0x1F
)

// Sponge is a stack-allocatable Keccak sponge supporting SHA3 and SHAKE.
type Sponge struct {
	a         [25]uint64
	buf       [RateSHAKE128]byte
	pos       int
	rate      int
	ds        uint8
	squeezing bool
}

// NewSHA3256 initializes a SHA3-256 sponge.
func NewSHA3256() Sponge {
	return Sponge{rate: RateSHA3256, ds: dsSHA3}
}

// NewSHA3512 initializes a SHA3-512 sponge.
func NewSHA3512() Sponge {
	return Sponge{rate: RateSHA3512, ds: dsSHA3}
}

// NewSHAKE128 initializes a SHAKE128 XOF sponge.
func NewSHAKE128() Sponge {
	return Sponge{rate: RateSHAKE128, ds: dsSHAKE}
}

// NewSHAKE256 initializes a SHAKE256 XOF sponge.
func NewSHAKE256() Sponge {
	return Sponge{rate: RateSHAKE256, ds: dsSHAKE}
}

// Zeroize clears the internal sponge state and buffer.
//
//go:noinline
func (s *Sponge) Zeroize() {
	clear(s.a[:])
	clear(s.buf[:])
	s.pos = 0
	runtime.KeepAlive(s)
}

func (s *Sponge) checkRate() int {
	r := s.rate
	if r <= 0 || r > len(s.buf) || r%8 != 0 {
		panic("keccak: uninitialized or invalid sponge rate")
	}
	return r
}

func (s *Sponge) xorBlock(blk []byte) {
	lanes := s.checkRate() / 8
	for i := 0; i < lanes && len(blk) >= 8; i++ {
		s.a[i] ^= binary.LittleEndian.Uint64(blk)
		blk = blk[8:]
	}
}

func (s *Sponge) extractBlock() {
	lanes := s.checkRate() / 8
	dst := s.buf[:]
	for i := 0; i < lanes && len(dst) >= 8; i++ {
		binary.LittleEndian.PutUint64(dst, s.a[i])
		dst = dst[8:]
	}
}

// Write absorbs p into the sponge. Writing after Read panics as a caller invariant bug.
func (s *Sponge) Write(p []byte) {
	rate := s.checkRate()
	if s.squeezing {
		panic("keccak: write after read")
	}
	buf := s.buf[:rate]
	pos := s.pos
	if pos < 0 || pos >= len(buf) {
		panic("keccak: invalid sponge write position")
	}
	for len(p) > 0 {
		if pos == 0 && len(p) >= rate {
			s.xorBlock(p[:rate])
			Permute24(&s.a)
			p = p[rate:]
			continue
		}
		pos, p = s.writeBufferedChunk(buf, pos, p)
	}
	s.pos = pos
}

func (s *Sponge) writeBufferedChunk(buf []byte, pos int, p []byte) (int, []byte) {
	if pos < 0 || pos >= len(buf) {
		return 0, p
	}
	n := copy(buf[pos:], p)
	pos += n
	if pos == len(buf) {
		s.xorBlock(buf)
		Permute24(&s.a)
		pos = 0
	}
	return pos, p[n:]
}

func (s *Sponge) pad() {
	rate := s.checkRate()
	buf := s.buf[:rate]
	pos := s.pos
	if pos < 0 || pos >= len(buf) {
		panic("keccak: invalid sponge pad position")
	}
	clear(buf[pos:])
	buf[pos] ^= s.ds
	buf[len(buf)-1] ^= 0x80
	s.xorBlock(buf)
	Permute24(&s.a)
	s.extractBlock()
	s.pos = 0
	s.squeezing = true
}

// Read squeezes len(out) bytes from the sponge into out.
func (s *Sponge) Read(out []byte) {
	rate := s.checkRate()
	if !s.squeezing {
		s.pad()
	}
	buf := s.buf[:rate]
	pos := s.pos
	if pos < 0 || pos > len(buf) {
		panic("keccak: invalid sponge read position")
	}
	for len(out) > 0 {
		if pos < 0 || pos >= len(buf) {
			Permute24(&s.a)
			s.extractBlock()
			pos = 0
		}
		if pos < 0 || pos >= len(buf) {
			break
		}
		n := copy(out, buf[pos:])
		pos += n
		out = out[n:]
	}
	s.pos = pos
}

// SumSHA3256 computes SHA3-256(data) with zero heap allocations.
func SumSHA3256(data []byte) [32]byte {
	var out [32]byte
	s := NewSHA3256()
	s.Write(data)
	s.Read(out[:])
	s.Zeroize()
	return out
}

// SumSHA3512 computes SHA3-512(data) with zero heap allocations.
func SumSHA3512(data []byte) [64]byte {
	var out [64]byte
	s := NewSHA3512()
	s.Write(data)
	s.Read(out[:])
	s.Zeroize()
	return out
}
