// Package entropy checks per-operation providers without replacing crypto/rand.
package entropy

import (
	"crypto/fips140"
	"crypto/rand"
	"errors"
	"io"
	"reflect"

	"gosuda.org/pqc"
	"gosuda.org/pqc/rng"
)

// Validate checks a required provider without making a request.
func Validate(p rng.Provider) error {
	if p == nil {
		return pqc.ErrInvalidInput
	}
	v := reflect.ValueOf(p)
	if nilable(v.Kind()) && v.IsNil() {
		return pqc.ErrInvalidInput
	}
	if fips140.Enforced() {
		return pqc.ErrPolicyViolation
	}
	return nil
}

func nilable(k reflect.Kind) bool {
	return k == reflect.Chan || k == reflect.Func || k == reflect.Map || k == reflect.Pointer || k == reflect.Slice
}

// Fill obtains the whole input from a required provider, wiping any partial result.
func Fill(p rng.Provider, dst []byte) error {
	if err := Validate(p); err != nil {
		return err
	}
	if err := p.GenerateRandom(dst); err != nil {
		pqc.ClearBytes(dst)
		return errors.Join(pqc.ErrEntropyUnavailable, err)
	}
	return nil
}

// CheckReader accepts only the two default forms of a standard signer argument.
func CheckReader(r io.Reader) error {
	if r == nil {
		return nil
	}
	t := reflect.TypeOf(r)
	if t != reflect.TypeOf(rand.Reader) || !t.Comparable() {
		return pqc.ErrRandomSourceNotAllowed
	}
	// The default reader is a zero value. A replacement may have interface
	// fields holding non-comparable values, even if its type is comparable.
	v := reflect.ValueOf(r)
	if (!v.IsZero() && !v.Comparable()) || r != rand.Reader {
		return pqc.ErrRandomSourceNotAllowed
	}
	return nil
}
