package hpke

import (
	"crypto/fips140"
	stdhpke "crypto/hpke"

	"gosuda.org/pqc"
)

func stdlibKEM(id uint16) (stdhpke.KEM, bool) {
	switch id {
	case pqc.KEMIDMLKEM768:
		return stdhpke.MLKEM768(), true
	case pqc.KEMIDMLKEM1024:
		return stdhpke.MLKEM1024(), true
	case pqc.KEMIDMLKEM768P256:
		return stdhpke.MLKEM768P256(), true
	case pqc.KEMIDMLKEM1024P384:
		return stdhpke.MLKEM1024P384(), true
	case pqc.KEMIDXWing:
		return stdhpke.MLKEM768X25519(), true
	default:
		return nil, false
	}
}

func stdlibKDF(id uint16) (stdhpke.KDF, bool) {
	switch id {
	case pqc.KDFIDHKDFSHA256:
		return stdhpke.HKDFSHA256(), true
	case pqc.KDFIDHKDFSHA384:
		return stdhpke.HKDFSHA384(), true
	case pqc.KDFIDHKDFSHA512:
		return stdhpke.HKDFSHA512(), true
	case pqc.KDFIDSHAKE128:
		return stdhpke.SHAKE128(), true
	case pqc.KDFIDSHAKE256:
		return stdhpke.SHAKE256(), true
	default:
		return nil, false
	}
}

func stdlibAEAD(id uint16) (stdhpke.AEAD, bool) {
	switch id {
	case aeadIDAES128GCM:
		return stdhpke.AES128GCM(), true
	case aeadIDAES256GCM:
		return stdhpke.AES256GCM(), true
	case aeadIDChaCha20Poly1305:
		return stdhpke.ChaCha20Poly1305(), true
	case aeadIDExportOnly:
		return stdhpke.ExportOnly(), true
	default:
		return nil, false
	}
}

func canDelegateFIPS(kemID uint16, kdf KDF, aead AEAD) (stdhpke.KDF, stdhpke.AEAD, bool) {
	if !fips140.Enabled() {
		return nil, nil, false
	}
	if _, ok := stdlibKEM(kemID); !ok {
		return nil, nil, false
	}
	skdf, ok := stdlibKDF(kdf.id)
	if !ok {
		return nil, nil, false
	}
	saead, ok := stdlibAEAD(aead.id)
	if !ok {
		return nil, nil, false
	}
	return skdf, saead, true
}

func checkSenderSuite(mode uint8, pk *PublicKey, kdf KDF, aead AEAD) error {
	if !pk.valid() {
		return pqc.ErrInvalidKey
	}
	if err := checkSuite(mode, pk.kem.desc.ID, kdf, aead); err != nil {
		return err
	}
	return nil
}

func checkRecipientSuite(mode uint8, sk *PrivateKey, kdf KDF, aead AEAD) error {
	if err := sk.checkAlive(); err != nil {
		return err
	}
	if err := checkSuite(mode, sk.kem.desc.ID, kdf, aead); err != nil {
		return err
	}
	return nil
}

func checkSuite(mode uint8, kemID uint16, kdf KDF, aead AEAD) error {
	if !kdf.valid() || !aead.valid() {
		return pqc.ErrUnsupportedSuite
	}
	return checkFIPSRuntimeSupport(mode, kemID, kdf, aead)
}

// checkFIPSRuntimeSupport rejects tuples that cannot run under Go's strict FIPS
// enforcement. It does not change a suite's Security metadata.
func checkFIPSRuntimeSupport(mode uint8, kemID uint16, kdf KDF, aead AEAD) error {
	if !fips140.Enforced() {
		return nil
	}
	if kemID == pqc.KEMIDXWing || aead.id == aeadIDChaCha20Poly1305 {
		return pqc.ErrUnsupportedSuite
	}
	if aead.isExportOnly() {
		return nil
	}
	// Local AES-GCM requires caller-supplied nonces, which are only allowed
	// through the standard library's delegated HPKE implementation.
	if mode == ModeBase {
		if _, _, ok := canDelegateFIPS(kemID, kdf, aead); ok {
			return nil
		}
	}
	return pqc.ErrUnsupportedSuite
}

func tryFIPSSender(pk *PublicKey, kdf KDF, aead AEAD, info []byte) ([]byte, *stdhpke.Sender, bool, error) {
	skdf, saead, ok := canDelegateFIPS(pk.kem.desc.ID, kdf, aead)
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
	enc, sender, err := stdhpke.NewSender(stdPK, skdf, saead, info)
	if err != nil {
		return nil, nil, true, pqc.ErrInvalidInput
	}
	return enc, sender, true, nil
}

func tryFIPSRecipient(args recipientSetup) (*stdhpke.Recipient, bool, error) {
	skdf, saead, ok := canDelegateFIPS(args.sk.kem.desc.ID, args.kdf, args.aead)
	if !ok {
		return nil, false, nil
	}
	if len(args.enc) != args.sk.kem.desc.EncSize {
		return nil, true, pqc.ErrInvalidCiphertext
	}
	if args.kdf.OneStage() && len(args.info) > maxExportLen {
		return nil, true, pqc.ErrInvalidInput
	}
	stdSK, err := args.sk.ToStdlibHPKEKey()
	if err != nil {
		return nil, true, err
	}
	r, err := stdhpke.NewRecipient(args.enc, stdSK, skdf, saead, args.info)
	if err != nil {
		return nil, true, pqc.ErrInvalidCiphertext
	}
	return r, true, nil
}
