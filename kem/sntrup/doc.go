// Package sntrup implements Streamlined NTRU Prime (sntrup761, sntrup1013, sntrup1277)
// with constant-time Bernstein-Yang divsteps inversion and strict canonical encoding.
//
// Security model: Streamlined NTRU Prime is an IND-CCA2 key encapsulation mechanism
// (DFR = 0), not a public-key encryption scheme. Encapsulate only encapsulates fresh
// internal uniform randomness and must never wrap arbitrary user bytes. Decapsulation
// uses implicit rejection on invalid ciphertexts; use sealbox, authbox, or
// gosuda.org/pqc/suites to encrypt arbitrary application data.
package sntrup
