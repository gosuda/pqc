// Package policy constructs operation-specific support results.
package policy

import "gosuda.org/pqc"

// Allow returns an affirmative decision only for a known backend.
func Allow(b pqc.Backend) pqc.OperationSupport {
	if b == pqc.BackendUnknown {
		return Deny(pqc.ErrUnsupportedSuite)
	}
	return pqc.OperationSupport{Backend: b, Allowed: true}
}

// Deny returns the reason a request is unavailable.
func Deny(reason error) pqc.OperationSupport {
	return pqc.OperationSupport{Reason: reason}
}
