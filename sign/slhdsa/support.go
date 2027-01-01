package slhdsa

import (
	"crypto/fips140"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/policy"
)

func localCryptoSupport() pqc.OperationSupport {
	if fips140.Enforced() {
		return policy.Deny(pqc.ErrPolicyViolation)
	}
	return policy.Allow(pqc.BackendLocal)
}

// Support reports availability of key generation and imports for p.
func (p Parameters) Support(op pqc.Operation) pqc.OperationSupport {
	if _, err := p.spec(); err != nil {
		return policy.Deny(err)
	}
	switch op {
	case pqc.OpImportPublicKey:
		return policy.Allow(pqc.BackendLocal)
	case pqc.OpGenerateKey, pqc.OpImportSeed, pqc.OpImportExpandedKey:
		return localCryptoSupport()
	default:
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
}

func (p Parameters) signatureSupport(op pqc.Operation) pqc.OperationSupport {
	if (op == pqc.OpSignDigest || op == pqc.OpVerifyDigest) && p.bound && p.ph == pqc.PreHashNone {
		return policy.Deny(pqc.ErrInvalidInput)
	}
	return localCryptoSupport()
}

// Support reports availability of exports and signing with default entropy.
func (sk *PrivateKey) Support(op pqc.Operation) pqc.OperationSupport {
	if sk == nil {
		return policy.Deny(pqc.ErrInvalidKey)
	}
	pk := sk.pub
	if pk == nil {
		return policy.Deny(pqc.ErrInvalidKey)
	}
	if sk.destroyed.Load() {
		return policy.Deny(pqc.ErrKeyDestroyed)
	}
	switch op {
	case pqc.OpExportSeed, pqc.OpExportExpanded:
		return policy.Allow(pqc.BackendLocal)
	case pqc.OpSign, pqc.OpSignDeterministic, pqc.OpSignDigest:
		return pk.params.signatureSupport(op)
	default:
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
}

// Support reports availability of exports and verification for pk.
func (pk *PublicKey) Support(op pqc.Operation) pqc.OperationSupport {
	if pk == nil || pk.rawLen == 0 {
		return policy.Deny(pqc.ErrInvalidKey)
	}
	switch op {
	case pqc.OpExportRaw:
		return policy.Allow(pqc.BackendLocal)
	case pqc.OpVerify, pqc.OpVerifyDigest:
		return pk.params.signatureSupport(op)
	default:
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
}
