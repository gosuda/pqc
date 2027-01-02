package mldsa

import (
	"crypto/fips140"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/policy"
)

// Support reports the availability of key generation and imports for p.
func (p Parameters) Support(op pqc.Operation) pqc.OperationSupport {
	if _, err := p.spec(); err != nil {
		return policy.Deny(err)
	}
	return keyOperationSupport(op)
}

func keyOperationSupport(op pqc.Operation) pqc.OperationSupport {
	switch op {
	case pqc.OpGenerateKey, pqc.OpImportSeed, pqc.OpImportPublicKey, pqc.OpImportExpandedKey:
		if stdMLDSAAvailable && fips140.Enabled() {
			if !stdModuleMLDSA {
				return policy.Deny(pqc.ErrUnsupportedSuite)
			}
			if op == pqc.OpImportExpandedKey {
				return policy.Allow(pqc.BackendMixed)
			}
			return policy.Allow(pqc.BackendStandard)
		}
		return policy.Allow(pqc.BackendLocal)
	default:
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
}

// Support reports the availability of signing and private-key exports for sk.
// For signing it describes the default entropy path.
func (sk *PrivateKey) Support(op pqc.Operation) pqc.OperationSupport {
	if sk == nil {
		return policy.Deny(pqc.ErrInvalidKey)
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	return sk.supportLocked(op)
}

// +checklocksread:sk.mu
func (sk *PrivateKey) supportLocked(op pqc.Operation) pqc.OperationSupport {
	if _, err := sk.activePublicLocked(); err != nil {
		return policy.Deny(err)
	}
	switch op {
	case pqc.OpExportSeed:
		if !sk.hasSeed {
			return policy.Deny(pqc.ErrNoSeed)
		}
	case pqc.OpExportExpanded:
		if sk.std.usesStdlib() {
			return policy.Deny(pqc.ErrKeyNotExportable)
		}
	case pqc.OpSign, pqc.OpSignDeterministic, pqc.OpSignDigest, pqc.OpSignExternalMu:
		return sk.signSupportLocked(op)
	default:
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
	return policy.Allow(pqc.BackendLocal)
}

// +checklocksread:sk.mu
func (sk *PrivateKey) signSupportLocked(op pqc.Operation) pqc.OperationSupport {
	if sk.std.usesStdlib() {
		return policy.Allow(pqc.BackendStandard)
	}
	if stdMLDSAAvailable && fips140.Enabled() {
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
	if op == pqc.OpSignDigest && fips140.Enabled() {
		return policy.Allow(pqc.BackendMixed)
	}
	return policy.Allow(pqc.BackendLocal)
}

// Support reports the availability of verification and raw export for pk.
func (pk *PublicKey) Support(op pqc.Operation) pqc.OperationSupport {
	if pk == nil || pk.rawLen == 0 {
		return policy.Deny(pqc.ErrInvalidKey)
	}
	switch op {
	case pqc.OpExportRaw:
	case pqc.OpVerify:
		if pk.std.usesStdlib() {
			return policy.Allow(pqc.BackendStandard)
		}
	case pqc.OpVerifyExternalMu, pqc.OpVerifyDigest:
		return extendedVerifySupport(op)
	default:
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
	return policy.Allow(pqc.BackendLocal)
}

func extendedVerifySupport(op pqc.Operation) pqc.OperationSupport {
	if stdMLDSAAvailable && fips140.Enforced() {
		return policy.Deny(pqc.ErrPolicyViolation)
	}
	if op == pqc.OpVerifyDigest && fips140.Enabled() {
		return policy.Allow(pqc.BackendMixed)
	}
	return policy.Allow(pqc.BackendLocal)
}
