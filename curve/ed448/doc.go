// Package ed448 implements RFC 8032 Ed448 and Ed448ph digital signatures over
// Edwards448 in constant time using formally verified Goldilocks field arithmetic
// and a shared fixed-base comb table.
//
// Verification enforces strict canonical SUF-CMA semantics: public keys and
// signature R components must be canonical encodings outside the 4-torsion
// subgroup, signature scalars S must be strictly less than L, and the
// cofactorless verification equation [S]B == R + [k]A is checked directly.
//
// PrivateKey is safe for concurrent use and wipes its secret material on
// Destroy. Use PrivateKey.AsSigner to supply a crypto.MessageSigner.
package ed448
