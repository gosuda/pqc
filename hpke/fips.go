package hpke

import (
	"crypto/fips140"
	stdhpke "crypto/hpke"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/policy"
)

// hpkePolicyError preserves the earlier unsupported-suite classification
// while making the policy denial distinguishable.
type hpkePolicyError struct{}

func (hpkePolicyError) Error() string {
	return pqc.ErrPolicyViolation.Error() + "\n" + pqc.ErrUnsupportedSuite.Error()
}

func (hpkePolicyError) Is(target error) bool {
	return target == pqc.ErrPolicyViolation || target == pqc.ErrUnsupportedSuite
}

func stdlibKEM(id uint16) stdhpke.KEM {
	k, _ := stdhpke.NewKEM(id)
	return k
}

func stdlibKDF(id uint16) (stdhpke.KDF, bool) {
	k, err := stdhpke.NewKDF(id)
	return k, err == nil
}

func stdlibAEAD(id uint16) (stdhpke.AEAD, bool) {
	a, err := stdhpke.NewAEAD(id)
	return a, err == nil
}

func concreteAlgorithms(kdf KDF, aead AEAD) (kdfAlgorithm, aeadAlgorithm) {
	if policy.IsNil(kdf) || policy.IsNil(aead) {
		return kdfAlgorithm{}, aeadAlgorithm{}
	}
	return kdf.hpkeKDF(), aead.hpkeAEAD()
}

type standardSuite struct {
	kdf  stdhpke.KDF
	aead stdhpke.AEAD
}

func delegation(pk *publicKey, kdf kdfAlgorithm, aead aeadAlgorithm) (standardSuite, bool) {
	if pk.std == nil {
		if !fips140.Enabled() {
			return standardSuite{}, false
		}
		if stdlibKEM(pk.kem.ID()) == nil {
			return standardSuite{}, false
		}
	}
	skdf, kdfOK := stdlibKDF(kdf.ID())
	saead, aeadOK := stdlibAEAD(aead.ID())
	return standardSuite{kdf: skdf, aead: saead}, kdfOK && aeadOK
}

func checkSenderSuite(mode uint8, pk *publicKey, kdf kdfAlgorithm, aead aeadAlgorithm) error {
	if err := pk.check(); err != nil {
		return err
	}
	if err := checkSuite(mode, pk, kdf, aead); err != nil {
		return err
	}
	if pk.std == nil {
		if err := pk.Support(pqc.OpEncapsulate).Reason; err != nil {
			return err
		}
	}
	return nil
}

func checkRecipientSuite(mode uint8, sk *privateKey, kdf kdfAlgorithm, aead aeadAlgorithm) error {
	if err := sk.checkAlive(); err != nil {
		return err
	}
	if err := checkSuite(mode, sk.pub, kdf, aead); err != nil {
		return err
	}
	if sk.pub.std == nil {
		if err := sk.Support(pqc.OpDecapsulate).Reason; err != nil {
			return err
		}
	}
	return nil
}

func checkSuite(mode uint8, pk *publicKey, kdf kdfAlgorithm, aead aeadAlgorithm) error {
	if !kdf.valid() || !aead.valid() {
		return pqc.ErrUnsupportedSuite
	}
	if pk.std != nil {
		if _, ok := delegation(pk, kdf, aead); mode != ModeBase || !ok {
			return pqc.ErrUnsupportedSuite
		}
	}
	return checkFIPSRuntimeSupport(mode, pk, kdf, aead)
}

func checkFIPSRuntimeSupport(mode uint8, pk *publicKey, kdf kdfAlgorithm, aead aeadAlgorithm) error {
	if !fips140.Enforced() {
		return nil
	}
	if pk.kem.ID() == pqc.KEMIDXWing || pk.kem.ID() == dhkemX25519 || aead.ID() == aeadIDChaCha20Poly1305 {
		return hpkePolicyError{}
	}
	if aead.isExportOnly() {
		return nil
	}
	// Local AES-GCM requires caller-supplied nonces; only delegated HPKE can
	// use it with strict enforcement.
	if _, ok := delegation(pk, kdf, aead); mode == ModeBase && ok {
		return nil
	}
	return hpkePolicyError{}
}

func tryStandardSender(pk *publicKey, kdf kdfAlgorithm, aead aeadAlgorithm, info []byte) ([]byte, *stdhpke.Sender, bool, error) {
	suite, ok := delegation(pk, kdf, aead)
	if !ok {
		return nil, nil, false, nil
	}
	if kdf.OneStage() && len(info) > maxExportLen {
		return nil, nil, true, pqc.ErrInvalidInput
	}
	stdPK, err := pk.ToStdlibHPKEKey()
	if err != nil {
		return nil, nil, true, err
	}
	enc, sender, err := stdhpke.NewSender(stdPK, suite.kdf, suite.aead, info)
	if err != nil {
		return nil, nil, true, pqc.ErrInvalidInput
	}
	return enc, sender, true, nil
}

func tryStandardRecipient(sk *privateKey, args recipientSetup) (*stdhpke.Recipient, bool, error) {
	suite, ok := delegation(sk.pub, args.kdf, args.aead)
	if !ok {
		return nil, false, nil
	}
	if len(args.enc) != sk.kem.EncSize() {
		return nil, true, pqc.ErrInvalidCiphertext
	}
	if args.kdf.OneStage() && len(args.info) > maxExportLen {
		return nil, true, pqc.ErrInvalidInput
	}
	stdSK, err := sk.ToStdlibHPKEKey()
	if err != nil {
		return nil, true, err
	}
	r, err := stdhpke.NewRecipient(args.enc, stdSK, suite.kdf, suite.aead, args.info)
	if err != nil {
		return nil, true, pqc.ErrInvalidCiphertext
	}
	return r, true, nil
}
