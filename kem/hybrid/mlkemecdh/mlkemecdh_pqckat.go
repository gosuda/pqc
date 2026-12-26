//go:build pqckat

package mlkemecdh

import (
	"crypto"
	"crypto/ecdh"
	stdmlkem "crypto/mlkem"
	"crypto/mlkem/mlkemtest"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/keccak"
	"gosuda.org/pqc/internal/subtleext"
)

// EncapsulateWithSeedForKAT performs derandomized hybrid encapsulation for known-answer testing.
func (pk *PublicKey) EncapsulateWithSeedForKAT(seed []byte) (sharedKey, ciphertext []byte, err error) {
	if pk == nil || pk.rawLen == 0 {
		return nil, nil, pqc.ErrInvalidKey
	}
	spec, err := pk.params.spec()
	if err != nil {
		return nil, nil, err
	}
	if len(seed) != spec.encSeedSize || len(seed) < 32 {
		return nil, nil, pqc.ErrInvalidInput
	}
	pkT, ok := pk.rawTail(spec.pqPKSize, spec.pkSize)
	if !ok || !spec.validCTBounds() {
		return nil, nil, pqc.ErrInvalidKey
	}
	return pk.encapsulateSeedValidated(spec, pkT, seed)
}

func (pk *PublicKey) encapsulateSeedValidated(spec paramSpec, pkT, seed []byte) (sharedKey, ciphertext []byte, err error) {
	if len(seed) < 32 {
		return nil, nil, pqc.ErrInvalidInput
	}
	ssPQ, ctPQ, err := encapsPQDeterministic(pk.pq, seed[:32])
	if err != nil {
		return nil, nil, err
	}
	defer subtleext.ClearBytes(ssPQ)
	ephT := deriveECDHKeyFromSeed(pk.t.Curve(), seed[32:])
	ssT, err := ephT.ECDH(pk.t)
	if err != nil {
		return nil, nil, pqc.ErrInvalidKey
	}
	defer subtleext.ClearBytes(ssT)
	ctT := ephT.PublicKey().Bytes()
	ss := spec.combineSharedSecret(ssPQ, ssT, ctT, pkT)

	ct := make([]byte, spec.ctSize)
	writeHybridCT(ct, ctPQ, ctT, spec)
	out := append([]byte(nil), ss[:]...)
	subtleext.Clear32(&ss)
	return out, ct, nil
}

func encapsPQDeterministic(pq crypto.Encapsulator, seed []byte) ([]byte, []byte, error) {
	switch k := pq.(type) {
	case *stdmlkem.EncapsulationKey768:
		return mlkemtest.Encapsulate768(k, seed)
	case *stdmlkem.EncapsulationKey1024:
		return mlkemtest.Encapsulate1024(k, seed)
	default:
		return nil, nil, pqc.ErrInvalidKey
	}
}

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
