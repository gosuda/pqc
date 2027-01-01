// Package rng defines explicit, per-call random sources for primitive operations.
// The default path uses crypto/rand. Providers are not registered globally.
package rng

// Provider fills dst completely on success. It must support concurrent calls
// and must not retain dst. Its caller owns its lifetime and reseeding policy.
type Provider interface {
	GenerateRandom(dst []byte) error
}
