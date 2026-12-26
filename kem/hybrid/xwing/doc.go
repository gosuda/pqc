// Package xwing implements the X-Wing (MLKEM768-X25519) hybrid KEM per
// draft-connolly-cfrg-xwing-kem-11 for RFC 9180bis / HPKE interoperability.
//
// Security model: X-Wing is a key encapsulation mechanism (IND-CCA2 / MAL-BIND-K-CT),
// not a public-key encryption scheme. Encapsulate only encapsulates fresh internal
// uniform randomness and must never wrap arbitrary user bytes. Decapsulation uses
// mixed rejection (explicit rejection for invalid or low-order X25519 points and
// implicit rejection for the ML-KEM-768 component); use sealbox, authbox, or hpke
// to encrypt arbitrary application data.
package xwing
