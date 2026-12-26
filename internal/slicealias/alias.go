// Package slicealias provides O(1) constant-time slice buffer overlap detection
// matching Go's standard crypto/internal/alias contract, isolated from fixed-width
// cryptographic arithmetic packages.
package slicealias

import "unsafe"

// AnyOverlap reports whether x and y share memory at any (not necessarily corresponding) index.
// The memory beyond the slice length is ignored.
func AnyOverlap(x, y []byte) bool {
	return len(x) > 0 && len(y) > 0 &&
		uintptr(unsafe.Pointer(&x[0])) <= uintptr(unsafe.Pointer(&y[len(y)-1])) &&
		uintptr(unsafe.Pointer(&y[0])) <= uintptr(unsafe.Pointer(&x[len(x)-1]))
}

// InexactOverlap reports whether x and y share memory at any non-corresponding index.
func InexactOverlap(x, y []byte) bool {
	if len(x) == 0 || len(y) == 0 || &x[0] == &y[0] {
		return false
	}
	return AnyOverlap(x, y)
}

// ProspectiveAppend reports whether appending extra bytes to dst will reuse dst's
// existing backing array, and if so returns the exact slice region dst[len(dst):len(dst)+extra]
// that will be overwritten.
func ProspectiveAppend(dst []byte, extra int) (out []byte, willReuse bool) {
	if extra <= 0 {
		return nil, false
	}
	origLen := len(dst)
	if cap(dst)-origLen < extra {
		return nil, false
	}
	return dst[origLen : origLen+extra], true
}
