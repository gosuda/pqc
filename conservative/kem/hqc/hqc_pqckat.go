//go:build pqckat

package hqc

import (
	"gosuda.org/pqc"
	"gosuda.org/pqc/conservative/internal/subtleext"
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
	case len(seed) == k+SaltSize && len(seed) >= k+SaltSize:
		rem := seed[k:]
		if len(rem) >= SaltSize {
			copy(salt[:], rem[:SaltSize])
		}
	case len(seed) == EncapsSeedSize:
		copy(salt[:], seed[32:48])
	default:
		return nil, nil, pqc.ErrInvalidInput
	}
	if len(seed) < k {
		return nil, nil, pqc.ErrInvalidInput
	}
	ss := make([]byte, SharedKeySize)
	ct := make([]byte, pk.params.ctBytes)
	pk.encapsCore(ss, ct, seed[:k], &salt)
	subtleext.ClearBytes(salt[:])
	return ss, ct, nil
}
