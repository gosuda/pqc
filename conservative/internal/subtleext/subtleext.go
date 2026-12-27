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

// IsNonZeroU64 returns 1 if v != 0 and 0 if v == 0 in constant time.
//
//ct:strict
//go:noinline
func IsNonZeroU64(v uint64) uint8 {
	return uint8((v | (^v + 1)) >> 63)
}

// SelectMaskU8 returns 0xFF when cond != 0 and 0x00 when cond == 0 in constant time.
//
//ct:strict
//go:noinline
func SelectMaskU8(cond uint8) uint8 {
	nonZero := (cond | (^cond + 1)) >> 7
	return uint8(0) - nonZero
}

// SelectMaskU16 returns 0xFFFF when cond != 0 and 0x0000 when cond == 0 in constant time.
//
//ct:strict
//go:noinline
func SelectMaskU16(cond uint16) uint16 {
	nonZero := (cond | (^cond + 1)) >> 15
	return uint16(0) - nonZero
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

// CopySlice copies src into dst when cond != 0 (len(dst) == len(src)) in constant time.
//
//go:noinline
func CopySlice(cond uint8, dst, src []byte) {
	mask := SelectMaskU8(cond)
	inv := ^mask
	n := min(len(dst), len(src))
	for i := range n {
		dst[i] = (src[i] & mask) | (dst[i] & inv)
	}
}

// ToI16 converts a two's-complement uint16 bit pattern to int16 in constant time.
//
//ct:strict
//go:noinline
func ToI16(u uint16) int16 {
	half := int16((u & 0x8000) >> 1)
	return int16(u&0x7FFF) - half - half
}

// ToI8 converts a two's-complement uint8 bit pattern to int8 in constant time.
//
//ct:strict
//go:noinline
func ToI8(u uint8) int8 {
	half := int8((u & 0x80) >> 1)
	return int8(u&0x7F) - half - half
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

// EqualBytes returns 1 if equal-length slices a and b are equal in constant time.
//
//go:noinline
func EqualBytes(a, b []byte) uint8 {
	if len(a) != len(b) {
		return 0
	}
	var diff uint8
	for i := range len(a) {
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

// ClearU64 overwrites a uint64 slice with zeros and marks it live.
//
//go:noinline
func ClearU64(b []uint64) {
	clear(b)
	runtime.KeepAlive(b)
}

// ClearI8 overwrites an int8 slice with zeros and marks it live.
//
//go:noinline
func ClearI8(b []int8) {
	clear(b)
	runtime.KeepAlive(b)
}

// ClearI16 overwrites an int16 slice with zeros and marks it live.
//
//go:noinline
func ClearI16(s []int16) {
	for i := range s {
		s[i] = 0
	}
	runtime.KeepAlive(s)
}

// ClearU16 overwrites a uint16 slice with zeros and marks it live.
//
//go:noinline
func ClearU16(b []uint16) {
	clear(b)
	runtime.KeepAlive(b)
}

// ClearU32 overwrites a uint32 slice with zeros and marks it live.
//
//go:noinline
func ClearU32(b []uint32) {
	clear(b)
	runtime.KeepAlive(b)
}

// Clear32Slice overwrites a slice of 32-byte arrays with zeros and marks it live.
//
//go:noinline
func Clear32Slice(b [][32]byte) {
	clear(b)
	runtime.KeepAlive(b)
}

// DeclassifyBool marks an explicitly justified public rejection-sampling branch
// (such as sntrup invertibility checks). It must never be invoked inside //ct:strict kernels.
//
//go:noinline
func DeclassifyBool(v bool, _ string) bool {
	return v
}
