//go:build pqckat

package frodo

import (
	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/subtleext"
)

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
	if !pk.encapsCore(ss, ct, seed[:lenMu], seed[lenMu:]) {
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
