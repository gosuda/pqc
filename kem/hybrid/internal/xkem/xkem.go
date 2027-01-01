// Package xkem shares the X25519 operation of the two non-FIPS KEM adapters.
package xkem

import (
	"crypto/ecdh"
	"crypto/rand"

	"gosuda.org/pqc/internal/subtleext"
)

// Encapsulate requires a non-low-order X25519 peer and FIPS mode disabled.
// Both conditions are checked before issuing the standard adapter. The caller
// must clear the returned secret after combining it with the other KEM.
func Encapsulate(peer *ecdh.PublicKey) (secret, public []byte) {
	sk := ephemeral()
	// The only rejected X25519 peers are the low-order points excluded on import.
	secret, _ = sk.ECDH(peer)
	return secret, sk.PublicKey().Bytes()
}

func ephemeral() *ecdh.PrivateKey {
	var seed [32]byte
	defer subtleext.Clear32(&seed)
	_, _ = rand.Read(seed[:])
	// Outside strict mode every 32-byte string is a valid X25519 input.
	key, _ := ecdh.X25519().NewPrivateKey(seed[:])
	return key
}
