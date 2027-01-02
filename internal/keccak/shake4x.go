package keccak

import (
	"encoding/binary"
	"runtime"
)

// Sponge4x executes four independent Keccak-f[1600] SHAKE128 or SHAKE256 sponges in parallel
// via Permute24x4 (2x2 ARMv8.2-A FEAT_SHA3 on arm64, 4-way AVX2 on amd64) with 0 heap allocations.
type Sponge4x struct {
	st   [4][25]uint64
	rate int
}

// InitSHAKE128x4 initializes four parallel SHAKE128 sponges from four equal-length inputs (len <= 167 bytes).
func (s *Sponge4x) InitSHAKE128x4(in0, in1, in2, in3 []byte) {
	s.init4(RateSHAKE128, [4][]byte{in0, in1, in2, in3})
}

// InitSHAKE256x4 initializes four parallel SHAKE256 sponges from four equal-length inputs (len <= 135 bytes).
func (s *Sponge4x) InitSHAKE256x4(in0, in1, in2, in3 []byte) {
	s.init4(RateSHAKE256, [4][]byte{in0, in1, in2, in3})
}

func (s *Sponge4x) init4(rate int, ins [4][]byte) {
	if !validSponge4xRate(rate) {
		panic("keccak: invalid 4x sponge rate") // nopanic:allow-internal-keccak-invariant
	}
	for k := range 4 {
		if !sponge4xValidAbsorbLen(rate, len(ins[k])) {
			panic("keccak: Sponge4x input length must be strictly less than rate") // nopanic:allow-internal-keccak-invariant
		}
	}
	s.rate = rate
	s.Zeroize()
	var blk [4][RateSHAKE128]byte
	for k := range 4 {
		absorbLane4(&s.st[k], &blk[k], ins[k], rate)
	}
	clearBlk4(&blk)
	Permute24x4(&s.st[0], &s.st[1], &s.st[2], &s.st[3])
}

func absorbLane4(st *[25]uint64, b *[RateSHAKE128]byte, src []byte, rate int) {
	words, ok := sponge4xPadLane(b, src, rate)
	if !ok {
		panic("keccak: invalid Sponge4x absorb lane") // nopanic:allow-internal-keccak-invariant
	}
	for w := range 21 {
		if w < words {
			st[w] = binary.LittleEndian.Uint64(b[w*8 : w*8+8])
		}
	}
}

//go:noinline
func clearBlk4(blk *[4][RateSHAKE128]byte) {
	clear(blk[:])
	runtime.KeepAlive(blk)
}

func squeezeLaneBlock(b *[RateSHAKE128]byte, st *[25]uint64, rate int) []byte {
	_, words, ok := sponge4xLaneParams(rate)
	if !ok || words <= 0 || words > 21 || rate <= 0 || rate > RateSHAKE128 {
		panic("keccak: invalid Sponge4x rate") // nopanic:allow-internal-keccak-invariant
	}
	for w := range 21 {
		if w < words {
			binary.LittleEndian.PutUint64(b[w*8:w*8+8], st[w])
		}
	}
	return b[:rate]
}

// SqueezeBlocks reads one rate-sized output block from each of the four sponges and permutes all four in parallel.
// Panics if the sponge is uninitialized or any output slice length does not equal the sponge rate.
func (s *Sponge4x) SqueezeBlocks(out0, out1, out2, out3 []byte) {
	rate := s.rate
	if !validSponge4xRate(rate) {
		panic("keccak: uninitialized Sponge4x") // nopanic:allow-internal-keccak-invariant
	}
	outs := [4][]byte{out0, out1, out2, out3}
	for k := range 4 {
		if !sponge4xValidSqueezeLen(rate, len(outs[k])) {
			panic("keccak: Sponge4x SqueezeBlocks output length must equal rate") // nopanic:allow-internal-keccak-invariant
		}
	}
	var blk [4][RateSHAKE128]byte
	for k := range 4 {
		copy(outs[k], squeezeLaneBlock(&blk[k], &s.st[k], rate))
	}
	clearBlk4(&blk)
	Permute24x4(&s.st[0], &s.st[1], &s.st[2], &s.st[3])
}

// ReadExact squeezes exact equal-length outputs into out0..out3.
// Panics if the sponge is uninitialized or output slice lengths differ.
func (s *Sponge4x) ReadExact(out0, out1, out2, out3 []byte) {
	rate := s.rate
	if !validSponge4xRate(rate) {
		panic("keccak: uninitialized Sponge4x") // nopanic:allow-internal-keccak-invariant
	}
	if !sponge4xEqualLens(len(out0), len(out1), len(out2), len(out3)) {
		panic("keccak: Sponge4x ReadExact requires equal-length outputs") // nopanic:allow-internal-keccak-invariant
	}
	outs := [4][]byte{out0, out1, out2, out3}
	var blk [4][RateSHAKE128]byte
	for len(outs[0]) > 0 {
		for k := range 4 {
			n := copy(outs[k], squeezeLaneBlock(&blk[k], &s.st[k], rate))
			if n <= len(outs[k]) {
				outs[k] = outs[k][n:]
			}
		}
		if len(outs[0]) > 0 {
			Permute24x4(&s.st[0], &s.st[1], &s.st[2], &s.st[3])
		}
	}
	clearBlk4(&blk)
}

// Zeroize wipes all four parallel Keccak states in place without DSE.
//
//ct:strict
//go:noinline
func (s *Sponge4x) Zeroize() {
	for k := range 4 { // ct:public-loop
		for i := range 25 { // ct:public-loop
			s.st[k][i] = 0
		}
	}
	runtime.KeepAlive(s)
}
