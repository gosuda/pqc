package subtleext

// Layer 1 Gobra-verified constant-time fixed-length array operations.

/*@
requires acc(dst) && acc(src, 1/8)
ensures  acc(dst) && acc(src, 1/8)
@*/

// Copy32 copies src into dst when cond != 0 and leaves dst unchanged when cond == 0.
//
//ct:strict
//go:noinline
func Copy32(cond uint8, dst, src *[32]byte) {
	mask := SelectMaskU8(cond)
	inv := ^mask
	//@ invariant 0 <= i && i <= 32 && acc(dst) && acc(src, 1/8)
	for i := 0; i <= 31; i++ { // ct:public-loop
		dst[i] = (src[i] & mask) | (dst[i] & inv)
	}
}

/*@
requires acc(dst) && acc(src, 1/8)
ensures  acc(dst) && acc(src, 1/8)
@*/

// Copy56 copies src into dst when cond != 0 and leaves dst unchanged when cond == 0.
//
//ct:strict
//go:noinline
func Copy56(cond uint8, dst, src *[56]byte) {
	mask := SelectMaskU8(cond)
	inv := ^mask
	//@ invariant 0 <= i && i <= 56 && acc(dst) && acc(src, 1/8)
	for i := 0; i <= 55; i++ { // ct:public-loop
		dst[i] = (src[i] & mask) | (dst[i] & inv)
	}
}

/*@
requires acc(a, 1/8) && acc(b, 1/8)
ensures  acc(a, 1/8) && acc(b, 1/8) && (res == 0 || res == 1)
@*/

// Equal32 returns 1 if a == b and 0 otherwise in constant time.
//
//ct:strict
//go:noinline
func Equal32(a, b *[32]byte) (res uint8) {
	var diff uint8
	//@ invariant 0 <= i && i <= 32 && acc(a, 1/8) && acc(b, 1/8)
	for i := 0; i <= 31; i++ { // ct:public-loop
		diff |= a[i] ^ b[i]
	}
	return IsZeroU8(diff)
}

/*@
requires acc(a, 1/8) && acc(b, 1/8)
ensures  acc(a, 1/8) && acc(b, 1/8) && (res == 0 || res == 1)
@*/

// Equal56 returns 1 if a == b and 0 otherwise in constant time.
//
//ct:strict
//go:noinline
func Equal56(a, b *[56]byte) (res uint8) {
	var diff uint8
	//@ invariant 0 <= i && i <= 56 && acc(a, 1/8) && acc(b, 1/8)
	for i := 0; i <= 55; i++ { // ct:public-loop
		diff |= a[i] ^ b[i]
	}
	return IsZeroU8(diff)
}

/*@
requires acc(a, 1/8)
ensures  acc(a, 1/8) && (res == 0 || res == 1)
@*/

// IsZero56 returns 1 if all 56 bytes of a are zero, and 0 otherwise, in constant time.
//
//ct:strict
//go:noinline
func IsZero56(a *[56]byte) (res uint8) {
	var diff uint8
	//@ invariant 0 <= i && i <= 56 && acc(a, 1/8)
	for i := 0; i <= 55; i++ { // ct:public-loop
		diff |= a[i]
	}
	return IsZeroU8(diff)
}
