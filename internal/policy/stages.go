package policy

import (
	"crypto/fips140"
	"reflect"

	"gosuda.org/pqc"
)

// BuiltinStage identifies concrete parameter values without importing the
// optional implementations into baseline binaries. A wrapper that reports the
// same algorithm name or embeds the same methods is still caller-controlled.
func BuiltinStage(stage pqc.KEM) bool {
	if IsNil(stage) {
		return false
	}
	t := reflect.TypeOf(stage)
	if t.Kind() == reflect.Pointer {
		t = t.Elem()
	}
	if t.Name() != "Parameters" {
		return false
	}
	switch t.PkgPath() {
	case "gosuda.org/pqc/kem/mlkem", "gosuda.org/pqc/kem/hqc", "gosuda.org/pqc/kem/sntrup":
		return true
	}
	return false
}

// StageSupport never invokes a caller-supplied callback during preflight.
func StageSupport(stage pqc.KEM, op pqc.Operation) pqc.OperationSupport {
	if IsNil(stage) {
		return Deny(pqc.ErrInvalidInput)
	}
	if BuiltinStage(stage) {
		builtin, ok := stage.(interface {
			Support(pqc.Operation) pqc.OperationSupport
		})
		if !ok {
			return Deny(pqc.ErrUnsupportedSuite)
		}
		return builtin.Support(op)
	}
	if fips140.Enforced() {
		return Deny(pqc.ErrPolicyViolation)
	}
	return Allow(pqc.BackendExternal)
}
