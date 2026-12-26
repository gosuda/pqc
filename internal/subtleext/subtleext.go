package subtleext

import "runtime"

// IsZeroU8 returns 1 if v == 0 and 0 otherwise in constant time.
//
//ct:strict
//go:noinline
func IsZeroU8(v uint8) uint8 {
	nonZero := (v | (^v + 1)) >> 7
	return 1 ^ nonZero
}

// IsNonZeroU32 returns 1 if v != 0 and 0 if v == 0 in constant time.
//
//ct:strict
//go:noinline
func IsNonZeroU32(v uint32) uint8 {
	return uint8((v | (^v + 1)) >> 31)
}

// SelectMaskU8 returns 0xFF when cond != 0 and 0x00 when cond == 0 in constant time.
//
//ct:strict
//go:noinline
func SelectMaskU8(cond uint8) uint8 {
	nonZero := (cond | (^cond + 1)) >> 7
	return uint8(0) - nonZero
}

// SelectMaskU32 returns 0xFFFFFFFF when cond != 0 and 0 when cond == 0 in constant time.
//
//ct:strict
//go:noinline
func SelectMaskU32(cond uint32) uint32 {
	nonZero := (cond | (^cond + 1)) >> 31
	return uint32(0) - nonZero
}

// SelectI16 returns a when cond != 0 and b when cond == 0 in constant time.
//
//ct:strict
//go:noinline
func SelectI16(cond uint16, a, b int16) int16 {
	nonZero := (cond | (^cond + 1)) >> 15
	mask := int16(0) - int16(nonZero)
	return b ^ ((a ^ b) & mask)
}

// SelectI32 returns a when cond != 0 and b when cond == 0 in constant time.
//
//ct:strict
//go:noinline
func SelectI32(cond uint32, a, b int32) int32 {
	nonZero := (cond | (^cond + 1)) >> 31
	mask := int32(0) - int32(nonZero)
	return b ^ ((a ^ b) & mask)
}

// Copy32 copies src into dst when cond != 0 and leaves dst unchanged when cond == 0.
//
//ct:strict
//go:noinline
func Copy32(cond uint8, dst, src *[32]byte) {
	mask := SelectMaskU8(cond)
	inv := ^mask
	for i := range 32 { // ct:public-loop
		dst[i] = (src[i] & mask) | (dst[i] & inv)
	}
}

// Copy56 copies src into dst when cond != 0 and leaves dst unchanged when cond == 0.
//
//ct:strict
//go:noinline
func Copy56(cond uint8, dst, src *[56]byte) {
	mask := SelectMaskU8(cond)
	inv := ^mask
	for i := range 56 { // ct:public-loop
		dst[i] = (src[i] & mask) | (dst[i] & inv)
	}
}

// Equal32 returns 1 if a == b and 0 otherwise in constant time.
//
//ct:strict
//go:noinline
func Equal32(a, b *[32]byte) uint8 {
	var diff uint8
	for i := range 32 { // ct:public-loop
		diff |= a[i] ^ b[i]
	}
	return IsZeroU8(diff)
}

// Equal56 returns 1 if a == b and 0 otherwise in constant time.
//
//ct:strict
//go:noinline
func Equal56(a, b *[56]byte) uint8 {
	var diff uint8
	for i := range 56 { // ct:public-loop
		diff |= a[i] ^ b[i]
	}
	return IsZeroU8(diff)
}

// IsZero56 returns 1 if all 56 bytes of a are zero, and 0 otherwise, in constant time.
//
//ct:strict
//go:noinline
func IsZero56(a *[56]byte) uint8 {
	var acc uint8
	for i := range 56 { // ct:public-loop
		acc |= a[i]
	}
	return IsZeroU8(acc)
}

// ClearBytes overwrites b with zeros and marks it live to inhibit dead-store elimination.
//
//go:noinline
func ClearBytes(b []byte) {
	clear(b)
	runtime.KeepAlive(b)
}

// Clear32 overwrites a 32-byte array with zeros.
//
//go:noinline
func Clear32(a *[32]byte) {
	clear(a[:])
	runtime.KeepAlive(a)
}

// Clear56 overwrites a 56-byte array with zeros.
//
//go:noinline
func Clear56(a *[56]byte) {
	clear(a[:])
	runtime.KeepAlive(a)
}

// ClearU64 overwrites a slice of uint64 words with zeros.
//
//go:noinline
func ClearU64(b []uint64) {
	clear(b)
	runtime.KeepAlive(b)
}

// ClearI8 overwrites a slice of int8 values with zeros.
//
//go:noinline
func ClearI8(b []int8) {
	clear(b)
	runtime.KeepAlive(b)
}

// ClearU16 overwrites a slice of uint16 values with zeros.
//
//go:noinline
func ClearU16(b []uint16) {
	clear(b)
	runtime.KeepAlive(b)
}

// ClearU32 overwrites a slice of uint32 values with zeros.
//
//go:noinline
func ClearU32(b []uint32) {
	clear(b)
	runtime.KeepAlive(b)
}

// Clear32Slice overwrites a slice of 32-byte arrays with zeros.
//
//go:noinline
func Clear32Slice(b [][32]byte) {
	clear(b)
	runtime.KeepAlive(b)
}

// DeclassifyBool marks an explicitly justified public rejection-sampling branch
// (such as FIPS 204 signing aborts or sntrup invertibility checks).
// It must never be invoked inside //ct:strict kernels.
//
//go:noinline
func DeclassifyBool(v bool, _ string) bool {
	return v
}
