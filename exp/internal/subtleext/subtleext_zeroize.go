package subtleext

import "runtime"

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
	if a == nil {
		return
	}
	clear(a[:])
	runtime.KeepAlive(a)
}

// ClearU16 overwrites a uint16 slice with zeros and marks it live.
//
//go:noinline
func ClearU16(b []uint16) {
	clear(b)
	runtime.KeepAlive(b)
}

// ClearI16 overwrites an int16 slice with zeros and marks it live.
//
//go:noinline
func ClearI16(b []int16) {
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

// ClearI32 overwrites an int32 slice with zeros and marks it live.
//
//go:noinline
func ClearI32(b []int32) {
	clear(b)
	runtime.KeepAlive(b)
}

// ClearU64 overwrites a uint64 slice with zeros and marks it live.
//
//go:noinline
func ClearU64(b []uint64) {
	clear(b)
	runtime.KeepAlive(b)
}

// DeclassifyBool marks an explicitly audited, mathematically secret-independent
// rejection-sampling predicate for symbolic constant-time verification.
//
//go:noinline
func DeclassifyBool(v bool, _ string) bool {
	return v
}
