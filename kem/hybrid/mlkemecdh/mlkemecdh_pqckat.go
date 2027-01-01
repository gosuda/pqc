//go:build pqckat

package mlkemecdh

import (
	"crypto/ecdh"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/keccak"
	"gosuda.org/pqc/internal/subtleext"
)

// EncapsulateWithSeedForKAT performs derandomized hybrid encapsulation for known-answer testing.
func (pk *PublicKey) EncapsulateWithSeedForKAT(seed []byte) (sharedKey, ciphertext []byte, err error) {
	if s := pk.Support(pqc.OpEncapsulate); !s.Allowed {
		return nil, nil, s.Reason
	}
	spec := paramTable[pk.params.id]
	if len(seed) != spec.encSeedSize {
		return nil, nil, pqc.ErrInvalidInput
	}
	ssPQ, ctPQ, err := pk.pq.EncapsulateWithSeedForKAT(seed[:32])
	if err != nil {
		return nil, nil, err
	}
	defer subtleext.ClearBytes(ssPQ)
	ephT := deriveECDHKeyFromSeed(pk.t.Curve(), seed[32:])
	ss := make([]byte, SharedKeySize)
	ct := make([]byte, spec.ctSize)
	if err := pk.finishEncapsulation(spec, encapResult{ss, ct}, encapResult{ssPQ, ctPQ}, ephT); err != nil {
		return nil, nil, err
	}
	return ss, ct, nil
}

func (a encapAdapter) EncapsulateWithSeedForKAT(seed []byte) ([]byte, []byte, error) {
	return a.pk.EncapsulateWithSeedForKAT(seed)
}

func (a decapAdapter) Destroy() { a.sk.Destroy() }

func deriveECDHKeyFromSeed(curve ecdh.Curve, raw []byte) *ecdh.PrivateKey {
	if k, err := curve.NewPrivateKey(raw); err == nil {
		return k
	}
	// Deterministic rejection fallback if raw >= curve order N.
	xof := keccak.NewSHAKE256()
	xof.Write(raw)
	defer xof.Zeroize()
	var buf [48]byte
	defer subtleext.ClearBytes(buf[:])
	n := min(len(raw), len(buf))
	for {
		xof.Read(buf[:n])
		if k, err := curve.NewPrivateKey(buf[:n]); err == nil {
			return k
		}
	}
}
