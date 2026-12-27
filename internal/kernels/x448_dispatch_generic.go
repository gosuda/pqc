//go:build purego || (!amd64 && !(arm64 && go1.27))

package kernels

// X448FeMul computes dst = a * b mod (2^448 - 2^224 - 1).
//
//ct:strict
//go:noinline
func X448FeMul(dst, a, b *[8]uint64) {
	X448FeMulPureGo(dst, a, b)
}

// X448FeSqr computes dst = a^2 mod (2^448 - 2^224 - 1).
//
//ct:strict
//go:noinline
func X448FeSqr(dst, a *[8]uint64) {
	X448FeSqrPureGo(dst, a)
}
