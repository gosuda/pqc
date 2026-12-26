// Package x448 implements RFC 7748 X448 Diffie-Hellman over Curve448 in constant time
// along with the constant-time implicit-rejection combiner helper for conservative hybrids.
package x448

import (
	"encoding/binary"

	"gosuda.org/pqc/conservative/internal/keccak"
	"gosuda.org/pqc/conservative/internal/subtleext"
)

const (
	// Size is the length in bytes of an X448 scalar, public key, or shared secret.
	Size = 56

	x448RejectDomain = "gosuda.pqc.x448.reject.v1"
)

var basePoint = [Size]byte{5}

// ScalarMult computes dst = X448(scalar, point) per RFC 7748 Section 5 in constant time.
// Low-order points yield the all-zero 56-byte output; callers requiring explicit rejection
// or constant-time implicit rejection must inspect subtleext.IsZero56(dst).
func ScalarMult(dst, scalar, point *[Size]byte) {
	var k [Size]byte
	copy(k[:], scalar[:])
	k[0] &= 252
	k[55] |= 128

	var x1, x2, z2, x3, z3 fieldElem
	feFromBytes(&x1, point)
	feOne(&x2)
	feZero(&z2)
	x3 = x1
	feOne(&z3)

	var a, aa, b, bb, e, c, d, da, cb, sum, diff, a24e, t fieldElem
	var swap uint8
	for bit := 447; bit >= 0; bit-- { // ct:public-loop
		kt := (k[bit/8] >> uint8(bit%8)) & 1
		swap ^= kt
		feCSwap(swap, &x2, &x3)
		feCSwap(swap, &z2, &z3)
		swap = kt

		feAdd(&a, &x2, &z2)
		feSqr(&aa, &a)
		feSub(&b, &x2, &z2)
		feSqr(&bb, &b)
		feSub(&e, &aa, &bb)
		feAdd(&c, &x3, &z3)
		feSub(&d, &x3, &z3)
		feMul(&da, &d, &a)
		feMul(&cb, &c, &b)
		feAdd(&sum, &da, &cb)
		feSqr(&x3, &sum)
		feSub(&diff, &da, &cb)
		feSqr(&diff, &diff)
		feMul(&z3, &x1, &diff)
		feMul(&x2, &aa, &bb)
		feMulA24(&a24e, &e)
		feAdd(&t, &aa, &a24e)
		feMul(&z2, &e, &t)
	}
	feCSwap(swap, &x2, &x3)
	feCSwap(swap, &z2, &z3)

	var z2Inv, res fieldElem
	feInv(&z2Inv, &z2)
	feMul(&res, &x2, &z2Inv)
	feToBytes(dst, &res)

	subtleext.Clear56(&k)
	for _, fe := range []*fieldElem{&x1, &x2, &z2, &x3, &z3, &a, &aa, &b, &bb, &e, &c, &d, &da, &cb, &sum, &diff, &a24e, &t, &z2Inv, &res} {
		subtleext.ClearU64(fe[:])
	}
}

// ScalarBaseMult computes dst = X448(scalar, basePoint(u=5)).
func ScalarBaseMult(dst, scalar *[Size]byte) {
	bp := basePoint
	ScalarMult(dst, scalar, &bp)
}

// RejectContext carries domain label and implicit-rejection secret z for X448 decapsulation.
type RejectContext struct {
	Label string
	Z     *[32]byte
}

// ScalarMultImplicitReject unconditionally computes BOTH the normal 56-byte X448 shared secret
// and the 56-byte rejection secret SHAKE256("gosuda.pqc.x448.reject.v1" || LP16(label) || z || peerPK, 56),
// then selects between them in constant time if the X448 output is all-zero.
func ScalarMultImplicitReject(dst, sk, peerPK *[Size]byte, rej RejectContext) {
	var ssOK, ssRej [Size]byte
	ScalarMult(&ssOK, sk, peerPK)

	xof := keccak.NewSHAKE256()
	xof.Write([]byte(x448RejectDomain))
	var lp [2]byte
	binary.BigEndian.PutUint16(lp[:], uint16(len(rej.Label)&0xFFFF))
	xof.Write(lp[:])
	xof.Write([]byte(rej.Label))
	xof.Write(rej.Z[:])
	xof.Write(peerPK[:])
	xof.Read(ssRej[:])
	xof.Zeroize()

	isZero := subtleext.IsZero56(&ssOK)
	*dst = ssOK
	subtleext.Copy56(isZero, dst, &ssRej)

	subtleext.Clear56(&ssOK)
	subtleext.Clear56(&ssRej)
}
