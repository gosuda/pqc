package keccak

import "gosuda.org/pqc/internal/kernels"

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

//ct:strict
//go:noinline
func permuteRoundPureGo(a *[25]uint64, rc uint64) {
	kernels.KeccakF1600Round(a, rc)
}

//ct:strict
//go:noinline
func permute24PureGo(a *[25]uint64) {
	for i := range 24 { // ct:public-loop
		permuteRoundPureGo(a, roundConstants[i])
	}
}

//ct:strict
//go:noinline
func permute12PureGo(a *[25]uint64) {
	for i := 12; i < 24; i++ { // ct:public-loop
		permuteRoundPureGo(a, roundConstants[i])
	}
}

// Permute24 runs the full 24-round Keccak-f[1600] permutation.
//
//ct:strict
//go:noinline
func Permute24(a *[25]uint64) {
	permute24Arch(a)
}

// Permute12 runs the 12-round Keccak-p[1600, 12] permutation used by TurboSHAKE.
//
//ct:strict
//go:noinline
func Permute12(a *[25]uint64) {
	permute12Arch(a)
}

// Permute24x4 executes four independent 24-round Keccak-f[1600] permutations.
//
//ct:strict
//go:noinline
func Permute24x4(s0, s1, s2, s3 *[25]uint64) {
	permute24x4Arch(s0, s1, s2, s3)
}
