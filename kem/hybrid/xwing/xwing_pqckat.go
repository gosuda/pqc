//go:build pqckat

package xwing

import (
	"crypto/ecdh"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/subtleext"
)

// EncapsulateWithSeedForKAT performs derandomized X-Wing encapsulation for known-answer testing.
func (pk *PublicKey) EncapsulateWithSeedForKAT(seed []byte) (sharedKey, ciphertext []byte, err error) {
	if s := pk.Support(pqc.OpEncapsulate); !s.Allowed {
		return nil, nil, s.Reason
	}
	if !validXWingEncapSeedLenCore(len(seed)) {
		return nil, nil, pqc.ErrInvalidInput
	}
	ssPQ, ctPQ, err := pk.pq.EncapsulateWithSeedForKAT(seed[:32])
	if err != nil {
		return nil, nil, err
	}
	defer subtleext.ClearBytes(ssPQ)
	ephX, err := ecdh.X25519().NewPrivateKey(seed[32:64])
	if err != nil {
		return nil, nil, pqc.ErrInvalidInput
	}
	ss := make([]byte, SharedKeySize)
	ct := make([]byte, CiphertextSize)
	if err := finishEncapsulation(encapResult{ss, ct}, encapResult{ssPQ, ctPQ}, ephX, pk.recipient()); err != nil {
		return nil, nil, err
	}
	return ss, ct, nil
}

func (a encapAdapter) EncapsulateWithSeedForKAT(seed []byte) ([]byte, []byte, error) {
	return a.pk.EncapsulateWithSeedForKAT(seed)
}

func (a decapAdapter) Destroy() { a.sk.Destroy() }
