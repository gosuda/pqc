// Package mldsa implements FIPS 204 ML-DSA (ML-DSA-44, ML-DSA-65, and ML-DSA-87)
// supporting pure, context-bound, ExternalMu, and HashML-DSA signing and verification.
//
// By default, signing and verification run the formally verified cleanroom core so
// private key material stays zeroizable via Destroy(). Under GODEBUG=fips140=on on
// Go 1.27+, operations delegate to Go stdlib crypto/mldsa.
package mldsa
