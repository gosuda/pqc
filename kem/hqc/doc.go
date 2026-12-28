// Package hqc implements HQC Specification v5.1 (reference v5.1.1: HQC-1, HQC-3,
// and HQC-5 over GF(2^8) mod 0x11b with compressed 32-byte dk_KEM) pending NIST FIPS 207.
//
// Security model: HQC is an IND-CCA2 code-based key encapsulation mechanism, not a
// public-key encryption scheme. Encapsulate only encapsulates fresh internal uniform
// randomness and must never wrap arbitrary user bytes (chosen inputs can amplify DFR).
// Decapsulation uses implicit rejection on invalid ciphertexts; use gosuda.org/pqc/suites
// with sealbox or authbox to encrypt arbitrary application data.
package hqc
