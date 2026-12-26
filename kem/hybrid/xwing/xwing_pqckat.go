//go:build pqckat

package xwing

import (
	"crypto/ecdh"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/kem/mlkem"
)

// EncapsulateWithSeedForKAT performs derandomized X-Wing encapsulation for known-answer testing.
func (pk *PublicKey) EncapsulateWithSeedForKAT(seed []byte) (sharedKey, ciphertext []byte, err error) {
	if pk == nil || !pk.ok {
		return nil, nil, pqc.ErrInvalidKey
	}
	if len(seed) != EncapsulationSeedSize {
		return nil, nil, pqc.ErrInvalidInput
	}
	ssPQ, ctPQ, err := pk.pq.EncapsulateWithSeedForKAT(seed[:32])
	if err != nil {
		return nil, nil, err
	}
	defer subtleext.ClearBytes(ssPQ)
	ephX, err := ecdh.X25519().NewPrivateKey(seed[32:64])
	if err != nil {
		return nil, nil, pqc.ErrInvalidInput
	}
	ssX, err := ephX.ECDH(pk.x)
	if err != nil {
		return nil, nil, pqc.ErrInvalidKey
	}
	defer subtleext.ClearBytes(ssX)
	ctX := ephX.PublicKey().Bytes()
	ss := combineSharedSecret(ssPQ, ssX, ctX, pk.raw[mlkem.MLKEM768PublicKeySize:])

	ct := make([]byte, CiphertextSize)
	copy(ct[:mlkem.MLKEM768CiphertextSize], ctPQ)
	copy(ct[mlkem.MLKEM768CiphertextSize:], ctX)
	out := append([]byte(nil), ss[:]...)
	subtleext.Clear32(&ss)
	return out, ct, nil
}
