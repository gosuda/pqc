//go:build pqckat

package hqc

import (
	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/subtleext"
)

// EncapsulateWithSeedForKAT performs derandomized HQC v5.1 encapsulation for known-answer testing.
// Accepts either kBytes+SaltSize bytes (m || salt) or 48 bytes (m in [:k], salt in [32:48]).
func (pk *PublicKey) EncapsulateWithSeedForKAT(seed []byte) (sharedKey, ciphertext []byte, err error) {
	if pk == nil || !pk.ok {
		return nil, nil, pqc.ErrInvalidKey
	}
	k := pk.params.k
	if k <= 0 || k > maxK {
		return nil, nil, pqc.ErrInvalidKey
	}
	var salt [SaltSize]byte
	switch {
	case len(seed) == k+SaltSize:
		copy(salt[:], seed[k:])
	case len(seed) == EncapsSeedSize:
		copy(salt[:], seed[32:48])
	default:
		return nil, nil, pqc.ErrInvalidInput
	}
	ss := make([]byte, SharedKeySize)
	ct := make([]byte, pk.params.ctBytes)
	ok := pk.encapsCore(ss, ct, seed[:k], &salt)
	subtleext.ClearBytes(salt[:])
	if !ok {
		subtleext.ClearBytes(ss)
		subtleext.ClearBytes(ct)
		return nil, nil, pqc.ErrInvalidKey
	}
	return ss, ct, nil
}

func (a encapAdapter) EncapsulateWithSeedForKAT(seed []byte) (sharedKey, ciphertext []byte, err error) {
	return a.pk.EncapsulateWithSeedForKAT(seed)
}

// Destroy lets the tagged KAT driver clean up a key it generated.
func (a decapAdapter) Destroy() { a.sk.Destroy() }
