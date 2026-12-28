// Package decaf448 implements the RFC 9496 decaf448 prime-order group and the
// draft-irtf-cfrg-cpace-18 CPACE-DECAF448-SHAKE256 dynamic generator derivation
// in constant time over Goldilocks field arithmetic.
//
// Group elements are canonically encoded as 56-byte little-endian strings.
// NewBasePoint and NewDynamicPoint enforce strict RFC 9496 canonical decoding
// and explicitly reject non-canonical encodings, invalid curve points, and the
// identity element.
//
// Fixed-basepoint elements (BasePoint, on B = 2*B_Ed448 per RFC 9496 Section 5)
// and CPace dynamic-generator elements (DynamicPoint, on G = DeriveGenerator(...))
// are represented by distinct types so callers cannot mix dynamic PAKE points
// into static basepoint Diffie-Hellman exchanges.
//
// Scalars are reduced from 112 uniform bytes modulo the subgroup order L
// without Ed448/X448 bit clamping and reject 0 mod L. Scalar is safe for
// concurrent use and zeroes its secret material in place on Destroy.
package decaf448
