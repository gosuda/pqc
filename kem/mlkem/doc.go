// Package mlkem implements FIPS 203 ML-KEM (ML-KEM-512, ML-KEM-768, and ML-KEM-1024).
//
// By default, encapsulation and decapsulation run the formally verified cleanroom core
// so private key material stays zeroizable via Destroy(). Under GODEBUG=fips140=on,
// ML-KEM-768 and ML-KEM-1024 delegate to Go stdlib crypto/mlkem.
//
// Security model: ML-KEM is a key encapsulation mechanism (IND-CCA2 / NM-CCA2), not a
// public-key encryption scheme. Encapsulate only encapsulates fresh internal uniform
// randomness and must never be repurposed to wrap arbitrary user bytes or passwords.
// Decapsulation uses Fujisaki-Okamoto implicit rejection, returning a pseudorandom
// fallback key rather than an error on corrupted ciphertexts; use sealbox, authbox,
// or hpke to encrypt arbitrary application data with integrity.
package mlkem
