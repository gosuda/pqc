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
	// RateSHAKE128 is the sponge rate in bytes for SHAKE128 and TurboSHAKE128.
	RateSHAKE128 = 168
	// RateSHAKE256 is the sponge rate in bytes for SHAKE256 and TurboSHAKE256.
	RateSHAKE256 = 136

	dsSHA3       uint8 = 0x06
	dsSHAKE      uint8 = 0x1F
	dsTurboSHAKE uint8 = 0x1F
)

// Sponge is a stack-allocatable Keccak sponge supporting SHA3, SHAKE, and TurboSHAKE.
type Sponge struct {
	a         [25]uint64
	buf       [RateSHAKE128]byte
	pos       int
	rate      int
	ds        uint8
	rounds12  bool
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

// NewTurboSHAKE128 initializes a TurboSHAKE128 sponge with RFC 9861 domain separation byte ds in [0x01, 0x7F].
// Passing ds == 0 defaults to 0x1F. Passing ds > 0x7F panics.
func NewTurboSHAKE128(ds uint8) Sponge {
	return Sponge{rate: RateSHAKE128, ds: validateTurboDS(ds), rounds12: true}
}

// NewTurboSHAKE256 initializes a TurboSHAKE256 sponge with RFC 9861 domain separation byte ds in [0x01, 0x7F].
// Passing ds == 0 defaults to 0x1F. Passing ds > 0x7F panics.
func NewTurboSHAKE256(ds uint8) Sponge {
	return Sponge{rate: RateSHAKE256, ds: validateTurboDS(ds), rounds12: true}
}

func validateTurboDS(ds uint8) uint8 {
	if ds == 0 {
		return dsTurboSHAKE
	}
	if ds > 0x7F {
		panic("keccak: TurboSHAKE domain separation byte must be in [0x01, 0x7F]")
	}
	return ds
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

func (s *Sponge) permute() {
	if s.rounds12 {
		Permute12(&s.a)
		return
	}
	Permute24(&s.a)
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
			s.permute()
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
		s.permute()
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
	s.permute()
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
			s.permute()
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

// SumSHAKE256 writes SHAKE256(data) into out.
func SumSHAKE256(out, data []byte) {
	s := NewSHAKE256()
	s.Write(data)
	s.Read(out)
	s.Zeroize()
}

// SumTurboSHAKE128 writes TurboSHAKE128(data, ds) into out.
func SumTurboSHAKE128(out, data []byte, ds uint8) {
	s := NewTurboSHAKE128(ds)
	s.Write(data)
	s.Read(out)
	s.Zeroize()
}

// SumTurboSHAKE256 writes TurboSHAKE256(data, ds) into out.
func SumTurboSHAKE256(out, data []byte, ds uint8) {
	s := NewTurboSHAKE256(ds)
	s.Write(data)
	s.Read(out)
	s.Zeroize()
}
