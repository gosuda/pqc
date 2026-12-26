package pqc

import "gosuda.org/pqc/internal/subtleext"

// ClearBytes overwrites b with zeros in a non-inlined leaf to inhibit dead-store
// elimination. It is safe to call with nil or empty slices.
//
//go:noinline
func ClearBytes(b []byte) {
	subtleext.ClearBytes(b)
}
