package keccak

import (
	"encoding/binary"
	"math"
	"runtime"

	"gosuda.org/pqc/internal/subtleext"
)

// State4x runs four independent equal-length SHAKE128 or SHAKE256 instances in lockstep.
type State4x struct {
	s         [4][25]uint64
	buf       [4][RateSHAKE128]byte
	rate      int
	pos       int
	absorbed  bool
	squeezing bool
}

// NewSHAKE128x4 initializes a 4-way parallel SHAKE128 state.
func NewSHAKE128x4() State4x {
	return State4x{rate: RateSHAKE128}
}

// NewSHAKE256x4 initializes a 4-way parallel SHAKE256 state.
func NewSHAKE256x4() State4x {
	return State4x{rate: RateSHAKE256}
}

// Zeroize clears all four sponge states and squeeze buffers.
//
//go:noinline
func (st *State4x) Zeroize() {
	for k := range 4 {
		clear(st.s[k][:])
		clear(st.buf[k][:])
	}
	st.pos = 0
	runtime.KeepAlive(st)
}

func (st *State4x) checkRate() int {
	r := st.rate
	if r <= 0 || r > RateSHAKE128 || r%8 != 0 {
		panic("keccak: uninitialized or invalid 4x state rate") // nopanic:allow-internal-keccak-invariant
	}
	return r
}

func (st *State4x) xorLaneBlock(k int, blk []byte, lanes int) {
	if k < 0 || k >= 4 || lanes <= 0 || lanes > 21 {
		panic("keccak: invalid 4x lane bounds") // nopanic:allow-internal-keccak-invariant
	}
	for i := 0; i < lanes && len(blk) >= 8; i++ {
		st.s[k][i] ^= binary.LittleEndian.Uint64(blk)
		blk = blk[8:]
	}
}

func (st *State4x) extractAll(lanes int) {
	if lanes <= 0 || lanes > 21 {
		panic("keccak: invalid 4x extract lanes") // nopanic:allow-internal-keccak-invariant
	}
	for k := range 4 {
		dst := st.buf[k][:]
		for i := 0; i < lanes && len(dst) >= 8; i++ {
			binary.LittleEndian.PutUint64(dst, st.s[k][i])
			dst = dst[8:]
		}
	}
}

// AbsorbOnce absorbs four equal-length inputs with SHAKE padding (0x1F ... 0x80).
func (st *State4x) AbsorbOnce(inputs [4][]byte) {
	rate := st.checkRate()
	if st.absorbed {
		panic("keccak: 4x AbsorbOnce called more than once") // nopanic:allow-internal-keccak-invariant
	}
	inLen := len(inputs[0])
	if len(inputs[1]) != inLen || len(inputs[2]) != inLen || len(inputs[3]) != inLen {
		panic("keccak: 4x absorb requires equal-length inputs") // nopanic:allow-internal-keccak-invariant
	}
	lanes := rate / 8
	cur := inputs
	for len(cur[0]) >= rate {
		for k := range 4 {
			in := cur[k]
			if len(in) < rate {
				panic("keccak: 4x length mismatch") // nopanic:allow-internal-keccak-invariant
			}
			st.xorLaneBlock(k, in[:rate], lanes)
			cur[k] = in[rate:]
		}
		Permute24x4(&st.s[0], &st.s[1], &st.s[2], &st.s[3])
	}
	st.absorbTail(cur, rate, lanes)
	st.absorbed = true
	st.pos = rate
}

func (st *State4x) absorbTail(cur [4][]byte, rate, lanes int) {
	rem := len(cur[0])
	if rem < 0 || rem >= rate || rate > RateSHAKE128 {
		panic("keccak: invalid 4x tail") // nopanic:allow-internal-keccak-invariant
	}
	var padBuf [RateSHAKE128]byte
	pad := padBuf[:rate]
	for k := range 4 {
		clear(pad)
		copy(pad, cur[k])
		pad[rem] ^= dsSHAKE
		pad[len(pad)-1] ^= 0x80
		st.xorLaneBlock(k, pad, lanes)
	}
	subtleext.ClearBytes(padBuf[:])
}

func (st *State4x) checkSqueezeBlocksPrecond(outs [4][]byte, nBlocks int) int {
	rate := st.checkRate()
	if !st.absorbed {
		panic("keccak: 4x squeeze before absorb") // nopanic:allow-internal-keccak-invariant
	}
	if st.squeezing && st.pos != rate {
		panic("keccak: 4x SqueezeBlocks cannot follow unaligned SqueezeBytes") // nopanic:allow-internal-keccak-invariant
	}
	const maxBlocks4x = math.MaxInt / RateSHAKE128
	if nBlocks < 0 || nBlocks > maxBlocks4x {
		panic("keccak: invalid 4x nBlocks") // nopanic:allow-internal-keccak-invariant
	}
	need := nBlocks * rate
	for k := range 4 {
		if len(outs[k]) < need {
			panic("keccak: 4x squeeze buffer too short") // nopanic:allow-internal-keccak-invariant
		}
	}
	return rate
}

// SqueezeBlocks squeezes nBlocks full rate-sized output blocks into four destination buffers.
func (st *State4x) SqueezeBlocks(outs [4][]byte, nBlocks int) {
	rate := st.checkSqueezeBlocksPrecond(outs, nBlocks)
	if rate <= 0 || rate > RateSHAKE128 {
		return
	}
	lanes := rate / 8
	cur := outs
	for range nBlocks {
		Permute24x4(&st.s[0], &st.s[1], &st.s[2], &st.s[3])
		st.extractAll(lanes)
		for k := range 4 {
			dst := cur[k]
			if len(dst) < rate {
				panic("keccak: 4x squeeze output short") // nopanic:allow-internal-keccak-invariant
			}
			copy(dst[:rate], st.buf[k][:rate])
			cur[k] = dst[rate:]
		}
	}
	st.squeezing = true
	st.pos = rate
}

func (st *State4x) checkSqueezeBytesPrecond(outs [4][]byte) int {
	rate := st.checkRate()
	if !st.absorbed {
		panic("keccak: 4x squeeze before absorb") // nopanic:allow-internal-keccak-invariant
	}
	outLen := len(outs[0])
	if len(outs[1]) != outLen || len(outs[2]) != outLen || len(outs[3]) != outLen {
		panic("keccak: 4x squeeze requires equal-length outputs") // nopanic:allow-internal-keccak-invariant
	}
	if st.pos < 0 || st.pos > rate {
		panic("keccak: invalid 4x squeeze cursor") // nopanic:allow-internal-keccak-invariant
	}
	return rate
}

// SqueezeBytes incrementally squeezes equal-length outputs into outs[0..3].
func (st *State4x) SqueezeBytes(outs [4][]byte) {
	rate := st.checkSqueezeBytesPrecond(outs)
	lanes := rate / 8
	cur := outs
	for len(cur[0]) > 0 {
		if st.pos < 0 || st.pos >= rate {
			Permute24x4(&st.s[0], &st.s[1], &st.s[2], &st.s[3])
			st.extractAll(lanes)
			st.pos = 0
		}
		cur = st.squeezeStep(cur, rate)
	}
	st.squeezing = true
}

func (st *State4x) squeezeStep(cur [4][]byte, rate int) [4][]byte {
	if rate <= 0 || rate > RateSHAKE128 {
		return cur
	}
	pos := st.pos
	var copied int
	for k := range 4 {
		src := st.buf[k][:rate]
		dst := cur[k]
		if pos < 0 || pos >= len(src) {
			break
		}
		n := copy(dst, src[pos:])
		if n >= 0 && n <= len(dst) {
			cur[k] = dst[n:]
		}
		copied = n
	}
	st.pos = pos + copied
	return cur
}
