//go:build pqckat

package xwing

import (
	"crypto/ecdh"
	stdmlkem "crypto/mlkem"
	"crypto/mlkem/mlkemtest"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/subtleext"
)

// EncapsulateWithSeedForKAT performs derandomized X-Wing encapsulation for known-answer testing.
func (pk *PublicKey) EncapsulateWithSeedForKAT(seed []byte) (sharedKey, ciphertext []byte, err error) {
	if pk == nil || !pk.ok {
		return nil, nil, pqc.ErrInvalidKey
	}
	if len(seed) != EncapsulationSeedSize {
		return nil, nil, pqc.ErrInvalidInput
	}
	ssPQ, ctPQ, err := mlkemtest.Encapsulate768(pk.pq, seed[:32])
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
	ss := combineSharedSecret(ssPQ, ssX, ctX, pk.raw[stdmlkem.EncapsulationKeySize768:])

	ct := make([]byte, CiphertextSize)
	copy(ct[:stdmlkem.CiphertextSize768], ctPQ)
	copy(ct[stdmlkem.CiphertextSize768:], ctX)
	out := append([]byte(nil), ss[:]...)
	subtleext.Clear32(&ss)
	return out, ct, nil
}
