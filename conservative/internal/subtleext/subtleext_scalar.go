package subtleext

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
