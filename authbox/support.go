package authbox

import (
	"crypto/fips140"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/boxaead"
	"gosuda.org/pqc/internal/policy"
)

// Support reports runtime support for a suite operation. For operations with
// distinct sender and recipient key roles, both roles must be supported.
// OpNewWriter covers the default, non-delegated stream. Delegation also
// requires generating an ephemeral signing key before writing the header.
func (s Suite) Support(op pqc.Operation) pqc.OperationSupport {
	if !s.valid() {
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
	switch op {
	case pqc.OpGenerateKey:
		return combineSupport(s.sig.keySupport(op), s.recipientSeedSupport())
	case pqc.OpParseKey:
		return combineSupport(s.sig.keySupport(pqc.OpImportPublicKey), s.sig.keySupport(pqc.OpImportSeed), s.recipientSeedSupport())
	case pqc.OpExportBinary, pqc.OpMarshalBinary:
		return policy.Allow(pqc.BackendLocal)
	case pqc.OpSeal, pqc.OpNewWriter:
		return combineSupport(s.envelopeSupport(op), s.sig.keySupport(pqc.OpImportSeed))
	case pqc.OpOpen, pqc.OpNewReader:
		return combineSupport(s.envelopeSupport(op), s.sig.keySupport(pqc.OpImportPublicKey))
	default:
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
}

func combineSupport(first pqc.OperationSupport, rest ...pqc.OperationSupport) pqc.OperationSupport {
	if !first.Allowed {
		return first
	}
	for _, next := range rest {
		if !next.Allowed {
			return next
		}
		if first.Backend != next.Backend {
			first.Backend = pqc.BackendMixed
		}
	}
	return first
}

func (s Suite) recipientSeedSupport() pqc.OperationSupport {
	return combineSupport(s.kemSupport(pqc.OpImportSeed), s.kemSupport(pqc.OpImportPublicKey))
}

func (s Suite) kemSupport(op pqc.Operation) pqc.OperationSupport {
	result := policy.Allow(pqc.BackendLocal)
	if fips140.Enabled() || s.prof.Classical == pqc.ClassicalKEMP521 {
		result.Backend = pqc.BackendMixed
	}
	for _, stage := range s.prof.Stages {
		result = combineSupport(result, policy.StageSupport(stage, op))
		if !result.Allowed {
			return result
		}
	}
	return result
}

func (s Suite) envelopeSupport(op pqc.Operation) pqc.OperationSupport {
	if err := boxaead.CheckRuntimeSupport(s.prof.AEAD); err != nil {
		return policy.Deny(err)
	}
	kemOp := pqc.OpEncapsulate
	if op == pqc.OpOpen || op == pqc.OpNewReader {
		kemOp = pqc.OpDecapsulate
	}
	return s.kemSupport(kemOp)
}

// Support reports the availability of Wire v3 public-key encoding.
func (vk *VerifyKey) Support(op pqc.Operation) pqc.OperationSupport {
	if vk == nil || !vk.suite.valid() || vk.raw == nil {
		return policy.Deny(pqc.ErrInvalidKey)
	}
	if op != pqc.OpMarshalBinary {
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
	return policy.Allow(pqc.BackendLocal)
}

// Support reports availability of key export and AuthBox sending operations.
func (sk *SigningKey) Support(op pqc.Operation) pqc.OperationSupport {
	if err := sk.checkAlive(); err != nil {
		return policy.Deny(err)
	}
	switch op {
	case pqc.OpExportBinary:
		return sk.signatureSupport(pqc.OpExportSeed)
	case pqc.OpSeal, pqc.OpNewWriter:
		return sk.sendSupport(sk.suite, op)
	default:
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
}

func (sk *SigningKey) sendSupport(recipient Suite, op pqc.Operation) pqc.OperationSupport {
	return combineSupport(recipient.envelopeSupport(op), sk.signatureSupport(pqc.OpSign))
}

func (sk *RecipientPrivateKey) receiveSupport(sender *VerifyKey, op pqc.Operation) pqc.OperationSupport {
	return combineSupport(sk.suite.envelopeSupport(op), sender.raw.Support(pqc.OpVerify))
}

func (sk *SigningKey) signatureSupport(op pqc.Operation) pqc.OperationSupport {
	raw := sk.signingKey()
	if raw == nil {
		return policy.Deny(pqc.ErrKeyDestroyed)
	}
	return raw.Support(op)
}

// Support reports the availability of Wire v3 public-key encoding.
func (pk *RecipientPublicKey) Support(op pqc.Operation) pqc.OperationSupport {
	if pk == nil || !pk.suite.valid() || pk.raw == nil {
		return policy.Deny(pqc.ErrInvalidKey)
	}
	if op != pqc.OpMarshalBinary {
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
	return policy.Allow(pqc.BackendLocal)
}

// Support reports availability of key export and AuthBox receiving operations.
func (sk *RecipientPrivateKey) Support(op pqc.Operation) pqc.OperationSupport {
	if err := sk.checkAlive(); err != nil {
		return policy.Deny(err)
	}
	switch op {
	case pqc.OpExportBinary:
		return policy.Allow(pqc.BackendLocal)
	case pqc.OpOpen, pqc.OpNewReader:
		return sk.suite.Support(op)
	default:
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
}
