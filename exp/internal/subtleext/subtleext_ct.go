package subtleext

// Layer 1 Gobra-verified constant-time slice and array operations for exp.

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

// CopySlice copies src into dst when cond != 0 (when len(dst) == len(src)) in constant time.
/*@
requires len(dst) == len(src)
requires forall i int :: 0 <= i && i < len(dst) ==> acc(&dst[i])
requires forall i int :: 0 <= i && i < len(src) ==> acc(&src[i], 1/8)
ensures  forall i int :: 0 <= i && i < len(dst) ==> acc(&dst[i])
ensures  forall i int :: 0 <= i && i < len(src) ==> acc(&src[i], 1/8)
@*/
//go:noinline
func CopySlice(cond uint8, dst, src []byte) {
	n := len(dst)
	if len(src) < n { //nolint:modernize // Gobra subset forbids builtin min
		n = len(src)
	}
	mask := byte(SelectMaskU8(cond))
	inv := byte(0xFF) ^ mask
	//@ invariant 0 <= i && i <= n && n == len(dst) && n == len(src)
	//@ invariant forall k int :: 0 <= k && k < len(dst) ==> acc(&dst[k])
	//@ invariant forall k int :: 0 <= k && k < len(src) ==> acc(&src[k], 1/8)
	for i := 0; i < n; {
		dst[i] = (src[i] & mask) | (dst[i] & inv)
		i++
	}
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
