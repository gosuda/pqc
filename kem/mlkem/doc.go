// Package mlkem implements FIPS 203 ML-KEM (ML-KEM-512, ML-KEM-768, and ML-KEM-1024).
//
// By default, encapsulation and decapsulation run the formally verified cleanroom core
// so private key material stays zeroizable via Destroy(). With FIPS mode enabled,
// ML-KEM-768 and ML-KEM-1024 delegate to crypto/mlkem, which does not support
// expanded private-key import or export. Strict enforcement bars native ML-KEM-512
// cryptographic operations. The no-error standard adapters for ML-KEM-512 are
// unavailable whenever FIPS mode is enabled.
//
// Security model: ML-KEM is a key encapsulation mechanism (IND-CCA2 / NM-CCA2), not a
// public-key encryption scheme. Encapsulate uses fresh randomness and must never
// be repurposed to wrap arbitrary user bytes or passwords. EncapsulateWithRNG is
// for trusted entropy providers and is available only on the local backend.
// Decapsulation uses Fujisaki-Okamoto implicit rejection, returning a pseudorandom
// fallback key rather than an error on corrupted ciphertexts; use sealbox, authbox,
// or hpke to encrypt arbitrary application data with integrity.
package mlkem
