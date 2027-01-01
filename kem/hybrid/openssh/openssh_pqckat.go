//go:build pqckat

package openssh

import (
	"crypto/ecdh"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/subtleext"
)

// EncapsulateWithSeedForKAT performs derandomized OpenSSH hybrid encapsulation for known-answer testing.
func (pk *PublicKey) EncapsulateWithSeedForKAT(seed []byte) (sharedKey, ciphertext []byte, err error) {
	if s := pk.Support(pqc.OpEncapsulate); !s.Allowed {
		return nil, nil, s.Reason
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
	ss := make([]byte, SharedKeySize)
	ct := make([]byte, CiphertextSize)
	if err := finishEncapsulation(encapResult{ss, ct}, encapResult{pqSS, pqCT}, ephSK, pk.x25); err != nil {
		return nil, nil, err
	}
	return ss, ct, nil
}

func (a encapAdapter) EncapsulateWithSeedForKAT(seed []byte) ([]byte, []byte, error) {
	return a.pk.EncapsulateWithSeedForKAT(seed)
}

func (a decapAdapter) Destroy() { a.sk.Destroy() }
