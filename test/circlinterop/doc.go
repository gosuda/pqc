// Package circlinterop hosts bit-level interoperability verification tests between
// gosuda.org/pqc and Cloudflare CIRCL (v1.6.5) in an isolated Go module so the
// root gosuda.org/pqc, conservative, and exp modules retain zero third-party
// cryptographic dependencies.
//
// Because the repository root go.work excludes this module to keep go.work.sum
// free of third-party dependencies, run commands inside this directory with
// GOWORK=off.
//
// Intentional exclusions from CIRCL interop:
//   - FrodoKEM-640-SHAKE: CIRCL implements the pre-ISO unsalted FrodoKEM-640-SHAKE
//     encoding (9720-byte ciphertext), whereas gosuda.org/pqc/conservative/kem/frodo
//     implements ISO/IEC 18033-2:2006/Amd 2:2026 salted FrodoKEM-640-SHAKE
//     (9752-byte ciphertext with 32-byte salt).
//   - CIRCL kem/hybrid raw-concatenation TLS hybrids: CIRCL's kem/hybrid schemes
//     target raw-concatenated TLS key shares rather than the draft-ietf-hpke-pq
//     SHA3-256 combiner used by gosuda.org/pqc/kem/hybrid/mlkemecdh.
package circlinterop
