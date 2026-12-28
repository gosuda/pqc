//go:build pqckat

package openssh

import (
	"crypto/ecdh"

	"gosuda.org/pqc"
	"gosuda.org/pqc/conservative/internal/subtleext"
)

// EncapsulateWithSeedForKAT performs derandomized OpenSSH hybrid encapsulation for known-answer testing.
func (pk *PublicKey) EncapsulateWithSeedForKAT(seed []byte) (sharedKey, ciphertext []byte, err error) {
	if pk == nil || !pk.ok {
		return nil, nil, pqc.ErrInvalidKey
	}
	if !validOpenSSHEncapsSeedLenCore(len(seed)) {
		return nil, nil, pqc.ErrInvalidInput
	}
	pqSS, pqCT, err := pk.pq.EncapsulateWithSeedForKAT(seed[:32])
	if err != nil {
		return nil, nil, err
	}
	defer subtleext.ClearBytes(pqSS)
	ephSK, err := ecdh.X25519().NewPrivateKey(seed[32:64])
	if err != nil {
		return nil, nil, pqc.ErrInvalidInput
	}
	xSS, err := ephSK.ECDH(pk.x25)
	if err != nil {
		return nil, nil, pqc.ErrInvalidKey
	}
	defer subtleext.ClearBytes(xSS)

	var ctBuf [CiphertextSize]byte
	if !packOpenSSHCiphertextCore(&ctBuf, pqCT, ephSK.PublicKey().Bytes()) {
		return nil, nil, pqc.ErrInvalidKey
	}
	ct := make([]byte, CiphertextSize)
	copy(ct, ctBuf[:])
	var ssBuf [SharedKeySize]byte
	combineOpenSSH(&ssBuf, pqSS, xSS)
	ss := make([]byte, SharedKeySize)
	copy(ss, ssBuf[:])
	subtleext.ClearBytes(ssBuf[:])
	return ss, ct, nil
}
