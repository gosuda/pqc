//go:build pqckat

package mceliece

import (
	"gosuda.org/pqc"
	"gosuda.org/pqc/conservative/internal/subtleext"
)

// EncapsulateWithSeedForKAT performs derandomized Classic McEliece encapsulation for known-answer testing.
func (pk *PublicKey) EncapsulateWithSeedForKAT(seed []byte) (sharedKey, ciphertext []byte, err error) {
	if pk == nil || !pk.ok {
		return nil, nil, pqc.ErrInvalidKey
	}
	if len(seed) != EncapsSeedSize {
		return nil, nil, pqc.ErrInvalidInput
	}
	var seedArr [EncapsSeedSize]byte
	copy(seedArr[:], seed)
	ss := make([]byte, SharedKeySize)
	ct := make([]byte, pk.params.ctBytes)
	pk.encapsFromSeed(ss, ct, &seedArr)
	subtleext.Clear32(&seedArr)
	return ss, ct, nil
}
