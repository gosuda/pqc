package x448

// Layer 1 Gobra-subset cleanroom RFC 7748 X448 core:
// key/scalar/shared-secret length validation, RFC 7748 scalar clamping bounds,
// 448-bit Montgomery ladder schedule and bit-extraction index bounds, and
// constant-time all-zero shared-secret rejection. Free of imports, locks,
// syscalls, clear(), range loops, and heap allocations.

const (
	// SeedSize is the length in bytes of an X448 private key seed.
	SeedSize = 56
	// PublicKeySize is the length in bytes of an X448 public key.
	PublicKeySize = 56
	// SharedKeySize is the length in bytes of an X448 shared secret.
	SharedKeySize = 56

	x448LadderBits = 448
)

type x448LadderSchedule struct {
	nextBit   int32
	remaining int32
}

/*@
pure
decreases
@*/

func validX448KeyLen(n int) bool {
	return n == PublicKeySize
}

/*@
pure
decreases
@*/

func validX448SeedLen(n int) bool {
	return n == SeedSize
}

/*@
pure
decreases
@*/

func validX448SharedLen(n int) bool {
	return n == SharedKeySize
}

/*@
requires acc(dst) && acc(src, 1/4)
requires forall i int :: 0 <= i && i < SeedSize ==> 0 <= src[i] && src[i] <= 255
ensures  acc(dst) && acc(src, 1/4)
ensures  forall i int :: 0 <= i && i < SeedSize ==> 0 <= src[i] && src[i] <= 255
ensures  forall i int :: 0 <= i && i < SeedSize ==> 0 <= dst[i] && dst[i] <= 255
ensures  0 <= dst[0] && dst[0] <= 252 && int(dst[0]) % 4 == 0
ensures  128 <= dst[55] && dst[55] <= 255
ensures  forall i int :: 1 <= i && i < 55 ==> dst[i] == src[i]
@*/

func x448ClampScalarCopy(dst, src *[SeedSize]byte) {
	//@ invariant 1 <= i && i <= 55 && acc(dst) && acc(src, 1/4)
	//@ invariant forall k int :: 0 <= k && k < SeedSize ==> 0 <= src[k] && src[k] <= 255
	//@ invariant forall k int :: 1 <= k && k < i ==> dst[k] == src[k] && 0 <= dst[k] && dst[k] <= 255
	for i := 1; i < 55; {
		dst[i] = src[i]
		i++
	}
	v0 := int(src[0])
	c0 := (v0 / 4) * 4
	dst[0] = byte(c0) //nolint:gosec // c0 in [0, 252]
	v55 := int(src[55])
	c55 := 128 + (v55 % 128)
	dst[55] = byte(c55)
}

/*@
pure
decreases
@*/

func validX448LadderSchedule(st x448LadderSchedule) bool {
	return 0 <= st.remaining && st.remaining <= x448LadderBits && st.nextBit == st.remaining-1
}

/*@
requires true
ensures  validX448LadderSchedule(st)
ensures  st.nextBit == x448LadderBits - 1 && st.remaining == x448LadderBits
@*/

func initX448LadderSchedule() (st x448LadderSchedule) {
	return x448LadderSchedule{
		nextBit:   x448LadderBits - 1,
		remaining: x448LadderBits,
	}
}

/*@
pure
decreases
@*/

func x448LadderFinished(st x448LadderSchedule) bool {
	return validX448LadderSchedule(st) && st.remaining == 0
}

/*@
requires true
ensures  ok == (0 <= bit && bit < x448LadderBits)
ensures  ok ==> 0 <= byteIdx && byteIdx < SeedSize && 0 <= bitOff && bitOff < 8 && byteIdx*8 + bitOff == bit
ensures  !ok ==> byteIdx == 0 && bitOff == 0
@*/

func x448LadderBitIndex(bit int) (byteIdx, bitOff int, ok bool) {
	if bit < 0 || bit >= x448LadderBits {
		return 0, 0, false
	}
	return bit / 8, bit % 8, true
}

/*@
requires true
ensures  ok == (validX448LadderSchedule(st) && st.remaining > 0)
ensures  ok ==> validX448LadderSchedule(next) && next.remaining == st.remaining - 1
ensures  ok ==> 0 <= bit && bit < x448LadderBits && bit == int(st.nextBit)
ensures  ok ==> 0 <= byteIdx && byteIdx < SeedSize && 0 <= bitOff && bitOff < 8 && byteIdx*8 + bitOff == bit
ensures  !ok ==> next == st && bit == 0 && byteIdx == 0 && bitOff == 0
@*/

func stepX448LadderSchedule(st x448LadderSchedule) (next x448LadderSchedule, bit, byteIdx, bitOff int, ok bool) {
	if !validX448LadderSchedule(st) || st.remaining <= 0 {
		return st, 0, 0, 0, false
	}
	bit = int(st.nextBit)
	byteIdx, bitOff, ok = x448LadderBitIndex(bit)
	if !ok {
		return st, 0, 0, 0, false
	}
	next = x448LadderSchedule{
		nextBit:   st.nextBit - 1,
		remaining: st.remaining - 1,
	}
	return next, bit, byteIdx, bitOff, true
}

/*@
requires acc(k, 1/4)
ensures  acc(k, 1/4)
ensures  ok == (0 <= byteIdx && byteIdx < SeedSize && 0 <= bitOff && bitOff < 8)
ensures  !ok ==> bit == 0
@*/

func x448ReadScalarBit(k *[SeedSize]byte, byteIdx, bitOff int) (bit uint8, ok bool) {
	if byteIdx < 0 || byteIdx >= SeedSize || bitOff < 0 || bitOff >= 8 {
		return 0, false
	}
	return (k[byteIdx] >> uint8(bitOff)) & 1, true
}

/*@
requires acc(ss, 1/4)
requires forall i int :: 0 <= i && i < SharedKeySize ==> 0 <= ss[i] && ss[i] <= 255
ensures  acc(ss, 1/4)
ensures  forall i int :: 0 <= i && i < SharedKeySize ==> 0 <= ss[i] && ss[i] <= 255
ensures  isZero ==> forall i int :: 0 <= i && i < SharedKeySize ==> ss[i] == 0
ensures  !isZero ==> exists i int :: 0 <= i && i < SharedKeySize && ss[i] != 0
@*/

func x448SharedSecretIsZero(ss *[SharedKeySize]byte) (isZero bool) {
	var sum int32
	//@ invariant 0 <= i && i <= SharedKeySize && acc(ss, 1/4)
	//@ invariant forall k int :: 0 <= k && k < SharedKeySize ==> 0 <= ss[k] && ss[k] <= 255
	//@ invariant 0 <= sum && sum <= 255 * int32(i)
	//@ invariant sum == 0 ==> forall k int :: 0 <= k && k < i ==> ss[k] == 0
	//@ invariant sum > 0 ==> exists k int :: 0 <= k && k < i && ss[k] != 0
	for i := 0; i < SharedKeySize; {
		sum += int32(ss[i])
		i++
	}
	return sum == 0
}

/*@
requires true
ensures  ok == !isZero
ensures  isZero ==> !ok
@*/

func x448AcceptSharedSecret(isZero bool) (ok bool) {
	return !isZero
}
