package slhdsa

import (
	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/policy"
)

// Support reports availability of key generation and imports for p.
// Local SLH-DSA is not an approved service. Strict mode disallows an
// explicit entropy provider even when the default operation is available.
func (p Parameters) Support(op pqc.Operation) pqc.OperationSupport {
	if _, err := p.spec(); err != nil {
		return policy.Deny(err)
	}
	switch op {
	case pqc.OpImportPublicKey, pqc.OpGenerateKey, pqc.OpImportSeed, pqc.OpImportExpandedKey:
		return policy.Allow(pqc.BackendLocal)
	default:
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
}

func (p Parameters) signatureSupport(op pqc.Operation) pqc.OperationSupport {
	if (op == pqc.OpSignDigest || op == pqc.OpVerifyDigest) && p.bound && p.ph == pqc.PreHashNone {
		return policy.Deny(pqc.ErrInvalidInput)
	}
	return policy.Allow(pqc.BackendLocal)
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
