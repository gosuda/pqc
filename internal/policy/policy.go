// Package policy constructs operation-specific support results.
package policy

import (
	"reflect"

	"gosuda.org/pqc"
)

// IsNil recognizes missing providers, including typed nil implementations.
func IsNil(value any) bool {
	if value == nil {
		return true
	}
	v := reflect.ValueOf(value)
	k := v.Kind()
	nilable := k == reflect.Chan || k == reflect.Func || k == reflect.Map || k == reflect.Pointer || k == reflect.Slice
	return nilable && v.IsNil()
}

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
