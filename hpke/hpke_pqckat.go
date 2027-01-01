//go:build pqckat

package hpke

import (
	"crypto/fips140"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/kem/mlkem"
)

// NewSenderWithSeedForKAT creates a deterministic ModeBase HPKE sender with
// caller-provided encapsulation randomness ikmE. It is for known-answer tests
// only, supports only standalone ML-KEM, and is unavailable in FIPS-only mode.
// ikmE must be 32 bytes and is not modified.
//
//nolint:complexity // exported API signature requires 5 parameters
func NewSenderWithSeedForKAT(key PublicKey, kd KDF, cipher AEAD, info, ikmE []byte) ([]byte, *Sender, error) {
	pk := concretePublicKey(key)
	if err := pk.check(); err != nil {
		return nil, nil, err
	}
	kdf, aead := concreteAlgorithms(kd, cipher)
	if !kdf.valid() || !aead.valid() {
		return nil, nil, pqc.ErrUnsupportedSuite
	}
	if fips140.Enforced() {
		return nil, nil, pqc.ErrUnsupportedSuite
	}
	switch pk.kem.desc.ID {
	case pqc.KEMIDMLKEM512, pqc.KEMIDMLKEM768, pqc.KEMIDMLKEM1024:
	default:
		return nil, nil, pqc.ErrUnsupportedSuite
	}
	mlkemPK, ok := pk.enc.(*mlkem.PublicKey)
	if !ok {
		return nil, nil, pqc.ErrUnsupportedSuite
	}
	ss, enc, err := mlkemPK.EncapsulateWithSeedForKAT(ikmE)
	if err != nil {
		return nil, nil, err
	}
	defer subtleext.ClearBytes(ss)
	ctx, err := newContext(keyScheduleArgs{mode: ModeBase, sharedSecret: ss, kemID: pk.kem.desc.ID, kemSec: pk.kem.Security(), kdf: kdf, aead: aead, info: info})
	if err != nil {
		return nil, nil, err
	}
	return enc, &Sender{ctx: ctx}, nil
}
