// Package frodo implements ISO/IEC 18033-2:2006/Amd 2:2026 salted FrodoKEM
// (FrodoKEM-640, FrodoKEM-976, and FrodoKEM-1344, AES and SHAKE variants).
//
// Security model: FrodoKEM is an IND-CCA2 unstructured-LWE key encapsulation mechanism,
// not a public-key encryption scheme. Encapsulate only encapsulates fresh internal
// uniform randomness and must never wrap arbitrary user bytes (chosen inputs can
// amplify DFR). Decapsulation uses implicit rejection on invalid ciphertexts; use
// gosuda.org/pqc/suites with sealbox or authbox to encrypt arbitrary application data.
package frodo
