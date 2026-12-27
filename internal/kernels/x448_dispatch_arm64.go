//go:build arm64 && !purego && go1.27

package kernels

//ct:strict
//go:noescape
func x448FeMulAsm(dst, a, b *[8]uint64)

//ct:strict
//go:noescape
func x448FeSqrAsm(dst, a *[8]uint64)

// X448FeMul computes dst = a * b mod (2^448 - 2^224 - 1).
//
//ct:strict
//go:noinline
func X448FeMul(dst, a, b *[8]uint64) {
	x448FeMulAsm(dst, a, b)
}

// X448FeSqr computes dst = a^2 mod (2^448 - 2^224 - 1).
//
//ct:strict
//go:noinline
func X448FeSqr(dst, a *[8]uint64) {
	x448FeSqrAsm(dst, a)
}
