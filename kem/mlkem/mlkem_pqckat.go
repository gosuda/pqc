//go:build pqckat

package mlkem

import (
	"crypto/fips140"
	"crypto/mlkem/mlkemtest"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/subtleext"
)

// EncapsulateWithSeedForKAT performs derandomized ML-KEM encapsulation for known-answer testing.
func (pk *PublicKey) EncapsulateWithSeedForKAT(seed []byte) (sharedKey, ciphertext []byte, err error) {
	raw := pk.rawBytes()
	if raw == nil {
		return nil, nil, pqc.ErrInvalidKey
	}
	if len(seed) != EncapsulationSeedSize {
		return nil, nil, pqc.ErrInvalidInput
	}
	if fips140.Enabled() {
		if pk.std768 != nil {
			return mlkemtest.Encapsulate768(pk.std768, seed)
		}
		if pk.std1k != nil {
			return mlkemtest.Encapsulate1024(pk.std1k, seed)
		}
	}
	spec, err := pk.params.spec()
	if err != nil {
		return nil, nil, err
	}
	var m [32]byte
	copy(m[:], seed)
	var ss [SharedKeySize]byte
	ct := make([]byte, spec.ctSize)
	spec.encapsInternal(raw, &m, &ss, ct)
	subtleext.Clear32(&m)
	out := append([]byte(nil), ss[:]...)
	subtleext.Clear32(&ss)
	return out, ct, nil
}
