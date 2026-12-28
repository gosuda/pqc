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

// Clear56 overwrites a 56-byte array with zeros.
//
//go:noinline
func Clear56(a *[56]byte) {
	if a == nil {
		return
	}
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
	clear(s)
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
