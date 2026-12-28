package keccak

import (
	"encoding/binary"
	"runtime"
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
	if !validSpongeRate(r) {
		panic("keccak: uninitialized or invalid sponge rate")
	}
	return r
}

func (s *Sponge) xorBlock(blk []byte) {
	lanes, ok := spongeRateLanes(s.rate)
	if !ok {
		panic("keccak: uninitialized or invalid sponge rate")
	}
	for i := 0; i < lanes && len(blk) >= 8; i++ {
		s.a[i] ^= binary.LittleEndian.Uint64(blk)
		blk = blk[8:]
	}
}

func (s *Sponge) extractBlock() {
	lanes, ok := spongeRateLanes(s.rate)
	if !ok {
		panic("keccak: uninitialized or invalid sponge rate")
	}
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
	if !validSpongeState(rate, s.pos, false) {
		panic("keccak: invalid sponge write position")
	}
	buf := s.buf[:rate]
	pos := s.pos
	for len(p) > 0 {
		pos, p = s.writeStep(buf, rate, pos, p)
	}
	s.pos = pos
}

func (s *Sponge) writeStep(buf []byte, rate, pos int, p []byte) (int, []byte) {
	take, doPermute, nextPos, ok := spongeAbsorbPlan(rate, pos, len(p))
	if !ok || pos < 0 || pos >= len(buf) || take <= 0 || take > len(p) {
		panic("keccak: invalid sponge absorb plan")
	}
	if pos == 0 && doPermute {
		s.xorBlock(p[:take])
		Permute24(&s.a)
		return nextPos, p[take:]
	}
	copy(buf[pos:], p[:take])
	if doPermute {
		s.xorBlock(buf)
		Permute24(&s.a)
	}
	return nextPos, p[take:]
}

func (s *Sponge) pad() {
	rate := s.checkRate()
	if !spongePadBlock(&s.buf, rate, s.pos, s.ds) {
		panic("keccak: invalid sponge pad position")
	}
	s.xorBlock(s.buf[:rate])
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
	if !validSpongeState(rate, s.pos, true) {
		panic("keccak: invalid sponge read position")
	}
	buf := s.buf[:rate]
	pos := s.pos
	for len(out) > 0 {
		pos, out = s.readStep(buf, rate, pos, out)
	}
	s.pos = pos
}

func (s *Sponge) readStep(buf []byte, rate, pos int, out []byte) (int, []byte) {
	needPermute, startPos, take, nextPos, ok := spongeSqueezePlan(rate, pos, len(out))
	if !ok || take <= 0 || take > len(out) || startPos < 0 || startPos >= len(buf) {
		panic("keccak: invalid sponge squeeze plan")
	}
	if needPermute {
		Permute24(&s.a)
		s.extractBlock()
	}
	copy(out[:take], buf[startPos:])
	return nextPos, out[take:]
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
