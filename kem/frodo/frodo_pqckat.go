//go:build pqckat

package frodo

import "gosuda.org/pqc"

// EncapsulateWithSeedForKAT performs derandomized FrodoKEM encapsulation for known-answer testing.
func (pk *PublicKey) EncapsulateWithSeedForKAT(seed []byte) (sharedKey, ciphertext []byte, err error) {
	if pk == nil || !pk.ok {
		return nil, nil, pqc.ErrInvalidKey
	}
	lenMu := pk.params.lenMu
	if len(seed) != pk.params.EncapsSeedSize() || lenMu <= 0 || lenMu > len(seed) {
		return nil, nil, pqc.ErrInvalidInput
	}
	ss := make([]byte, pk.params.lenSS)
	ct := make([]byte, pk.params.ctBytes)
	pk.encapsCore(ss, ct, seed[:lenMu], seed[lenMu:])
	return ss, ct, nil
}
