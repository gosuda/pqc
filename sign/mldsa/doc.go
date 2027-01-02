// Package mldsa implements FIPS 204 ML-DSA (ML-DSA-44, ML-DSA-65, and ML-DSA-87)
// supporting pure, context-bound, ExternalMu, and HashML-DSA signing and verification.
//
// By default, signing and verification use the cleanroom backend. On Go 1.27
// and later with FIPS 140 enabled, seed-backed keys use crypto/mldsa, which
// does not expose expanded keys or accept external randomness for signing.
// Use Support to inspect which operations are available in the current mode.
//
// Destroy clears the private material this package owns. It does not revoke
// previously exported bytes or clear opaque copies inside crypto/mldsa.
package mldsa
