//go:build pqckat

package mlkem

import (
	"crypto/mlkem/mlkemtest"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/secretmem"
)

// EncapsulateWithSeedForKAT performs derandomized ML-KEM encapsulation for known-answer testing.
func (pk *PublicKey) EncapsulateWithSeedForKAT(seed []byte) (sharedKey, ciphertext []byte, err error) {
	if support := pk.Support(pqc.OpEncapsulate); !support.Allowed {
		return nil, nil, support.Reason
	}
	if len(seed) != EncapsulationSeedSize {
		return nil, nil, pqc.ErrInvalidInput
	}
	if pk.std768 != nil {
		return mlkemtest.Encapsulate768(pk.std768, seed)
	}
	if pk.std1k != nil {
		return mlkemtest.Encapsulate1024(pk.std1k, seed)
	}
	spec := paramTable[pk.params.id]
	m := [EncapsulationSeedSize]byte(seed)
	ss := new([SharedKeySize]byte)
	ct := make([]byte, spec.ctSize)
	pk.encapsulateLocal(spec, &m, ss, ct)
	return ss[:], ct, nil
}

func (a encapAdapter) EncapsulateWithSeedForKAT(seed []byte) ([]byte, []byte, error) {
	return a.pk.EncapsulateWithSeedForKAT(seed)
}

func (a decapAdapter) Destroy() {
	a.sk.Destroy()
}

// ValidateExpandedKeyForKAT checks the expanded encoding for ACVP key validity
// tests. It does not perform the operational import pairwise check or return a key.
func (p Parameters) ValidateExpandedKeyForKAT(dk []byte) error {
	spec, err := p.spec()
	if err != nil {
		return err
	}
	var valid bool
	secretmem.Do(func() {
		valid = validateExpandedDK(spec, dk)
	})
	if !valid {
		return pqc.ErrInvalidKey
	}
	return nil
}
