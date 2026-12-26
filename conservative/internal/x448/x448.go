// Package x448 delegates temporarily to root gosuda.org/pqc/x448 for legacy hybrid
// packages until those packages are retired.
package x448

import (
	"encoding/binary"

	"gosuda.org/pqc/conservative/internal/keccak"
	"gosuda.org/pqc/conservative/internal/subtleext"
	rootx448 "gosuda.org/pqc/x448"
)

const (
	// Size is the length in bytes of an X448 scalar, public key, or shared secret.
	Size = 56

	x448RejectDomain = "gosuda.pqc.x448.reject.v1"
)

// ScalarMult computes dst = X448(scalar, point) per RFC 7748 Section 5 in constant time.
func ScalarMult(dst, scalar, point *[Size]byte) {
	priv, err := rootx448.NewPrivateKey(scalar[:])
	if err != nil {
		subtleext.Clear56(dst)
		return
	}
	defer priv.Destroy()
	pub, err := rootx448.NewPublicKey(point[:])
	if err != nil {
		subtleext.Clear56(dst)
		return
	}
	if err := priv.ECDHTo(dst[:], pub); err != nil {
		subtleext.Clear56(dst)
	}
}

// ScalarBaseMult computes dst = X448(scalar, basePoint(u=5)).
func ScalarBaseMult(dst, scalar *[Size]byte) {
	priv, err := rootx448.NewPrivateKey(scalar[:])
	if err != nil {
		subtleext.Clear56(dst)
		return
	}
	defer priv.Destroy()
	copy(dst[:], priv.PublicKey().Bytes())
}

// RejectContext carries domain label and implicit-rejection secret z for X448 decapsulation.
type RejectContext struct {
	Label string
	Z     *[32]byte
}

// ScalarMultImplicitReject computes normal X448 shared secret and implicit rejection fallback.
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
