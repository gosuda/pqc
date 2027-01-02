//go:build pqckat

package mceliece

import (
	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/subtleext"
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

func (a encapAdapter) EncapsulateWithSeedForKAT(seed []byte) (sharedKey, ciphertext []byte, err error) {
	return a.pk.EncapsulateWithSeedForKAT(seed)
}

// Destroy lets the tagged KAT driver clean up a key it generated.
func (a decapAdapter) Destroy() { a.sk.Destroy() }
