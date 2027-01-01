// Package slhdsa implements the 12 FIPS 205 SLH-DSA parameter sets.
//
// The parameter constructors default to unbound keys. Use Parameters.WithPreHash
// when a key is restricted to one signature mode. Raw key encodings do not carry
// that restriction, so import with the same bound Parameters to preserve it.
package slhdsa
