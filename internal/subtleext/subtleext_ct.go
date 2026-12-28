package subtleext

// Layer 1 Gobra-verified constant-time fixed-length array and slice operations.

// Copy32 copies src into dst when cond != 0 and leaves dst unchanged when cond == 0.
/*@
requires acc(dst) && acc(src, 1/8)
ensures  acc(dst) && acc(src, 1/8)
@*/
//ct:strict
//go:noinline
func Copy32(cond uint8, dst, src *[32]byte) {
	mask := byte(SelectMaskU8(cond))
	inv := byte(0xFF) ^ mask
	//@ invariant 0 <= i && i <= 32 && acc(dst) && acc(src, 1/8)
	for i := 0; i <= 31; i++ { // ct:public-loop
		dst[i] = (src[i] & mask) | (dst[i] & inv)
	}
}

// Copy56 copies src into dst when cond != 0 and leaves dst unchanged when cond == 0.
/*@
requires acc(dst) && acc(src, 1/8)
ensures  acc(dst) && acc(src, 1/8)
@*/
//ct:strict
//go:noinline
func Copy56(cond uint8, dst, src *[56]byte) {
	mask := byte(SelectMaskU8(cond))
	inv := byte(0xFF) ^ mask
	//@ invariant 0 <= i && i <= 56 && acc(dst) && acc(src, 1/8)
	for i := 0; i <= 55; i++ { // ct:public-loop
		dst[i] = (src[i] & mask) | (dst[i] & inv)
	}
}

// CopySlice copies src into dst when cond != 0 (len(dst) == len(src)) in constant time.
/*@
requires forall i int :: 0 <= i && i < len(dst) ==> acc(&dst[i])
requires forall i int :: 0 <= i && i < len(src) ==> acc(&src[i], 1/8)
ensures  forall i int :: 0 <= i && i < len(dst) ==> acc(&dst[i])
ensures  forall i int :: 0 <= i && i < len(src) ==> acc(&src[i], 1/8)
@*/
//go:noinline
func CopySlice(cond uint8, dst, src []byte) {
	mask := byte(SelectMaskU8(cond))
	inv := byte(0xFF) ^ mask
	n := len(dst)
	if len(src) < n { //nolint:modernize // Gobra subset forbids builtin min
		n = len(src)
	}
	//@ invariant 0 <= i && i <= n && n <= len(dst) && n <= len(src)
	//@ invariant forall k int :: 0 <= k && k < len(dst) ==> acc(&dst[k])
	//@ invariant forall k int :: 0 <= k && k < len(src) ==> acc(&src[k], 1/8)
	for i := 0; i < n; {
		dst[i] = (src[i] & mask) | (dst[i] & inv)
		i++
	}
}

// Equal32 returns 1 if a == b and 0 otherwise in constant time.
/*@
requires acc(a, 1/8) && acc(b, 1/8)
ensures  acc(a, 1/8) && acc(b, 1/8) && (res == 0 || res == 1)
@*/
//ct:strict
//go:noinline
func Equal32(a, b *[32]byte) (res uint8) {
	var diff byte
	//@ invariant 0 <= i && i <= 32 && acc(a, 1/8) && acc(b, 1/8)
	for i := 0; i <= 31; i++ { // ct:public-loop
		diff |= a[i] ^ b[i]
	}
	return IsZeroU8(uint8(diff))
}

// Equal56 returns 1 if a == b and 0 otherwise in constant time.
/*@
requires acc(a, 1/8) && acc(b, 1/8)
ensures  acc(a, 1/8) && acc(b, 1/8) && (res == 0 || res == 1)
@*/
//ct:strict
//go:noinline
func Equal56(a, b *[56]byte) (res uint8) {
	var diff byte
	//@ invariant 0 <= i && i <= 56 && acc(a, 1/8) && acc(b, 1/8)
	for i := 0; i <= 55; i++ { // ct:public-loop
		diff |= a[i] ^ b[i]
	}
	return IsZeroU8(uint8(diff))
}

// EqualBytes returns 1 if equal-length slices a and b are equal in constant time.
/*@
requires forall i int :: 0 <= i && i < len(a) ==> acc(&a[i], 1/8)
requires forall i int :: 0 <= i && i < len(b) ==> acc(&b[i], 1/8)
ensures  forall i int :: 0 <= i && i < len(a) ==> acc(&a[i], 1/8)
ensures  forall i int :: 0 <= i && i < len(b) ==> acc(&b[i], 1/8)
ensures  res == 0 || res == 1
@*/
//go:noinline
func EqualBytes(a, b []byte) (res uint8) {
	if len(a) != len(b) {
		return uint8(0)
	}
	var diff byte
	n := len(a)
	//@ invariant 0 <= i && i <= n && n == len(a) && n == len(b)
	//@ invariant forall k int :: 0 <= k && k < len(a) ==> acc(&a[k], 1/8)
	//@ invariant forall k int :: 0 <= k && k < len(b) ==> acc(&b[k], 1/8)
	for i := 0; i < n; {
		diff |= a[i] ^ b[i]
		i++
	}
	return IsZeroU8(uint8(diff))
}

// IsZero56 returns 1 if all 56 bytes of a are zero, and 0 otherwise, in constant time.
/*@
requires acc(a, 1/8)
ensures  acc(a, 1/8) && (res == 0 || res == 1)
@*/
//ct:strict
//go:noinline
func IsZero56(a *[56]byte) (res uint8) {
	var diff byte
	//@ invariant 0 <= i && i <= 56 && acc(a, 1/8)
	for i := 0; i <= 55; i++ { // ct:public-loop
		diff |= a[i]
	}
	return IsZeroU8(uint8(diff))
}
