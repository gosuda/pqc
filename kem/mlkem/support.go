package mlkem

import (
	"crypto/fips140"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/policy"
)

func operationPolicy(backend pqc.Backend) pqc.OperationSupport {
	if backend == pqc.BackendLocal && fips140.Enforced() {
		return policy.Deny(pqc.ErrPolicyViolation)
	}
	return policy.Allow(backend)
}

// Support reports whether the parameter set can perform op with the selected
// backend and current runtime policy. It does not inspect input or draw entropy.
func (p Parameters) Support(op pqc.Operation) pqc.OperationSupport {
	if !p.valid() {
		return policy.Deny(pqc.ErrInvalidKey)
	}
	backend := p.backend()
	switch op {
	case pqc.OpImportPublicKey, pqc.OpExportRaw:
		return policy.Allow(backend)
	case pqc.OpGenerateKey, pqc.OpImportSeed, pqc.OpEncapsulate:
		return operationPolicy(backend)
	case pqc.OpImportExpandedKey:
		if backend == pqc.BackendStandard {
			return policy.Deny(pqc.ErrUnsupportedSuite)
		}
		return operationPolicy(backend)
	default:
		return keySupport(op, backend, true)
	}
}

func (p Parameters) backend() pqc.Backend {
	if fips140.Enabled() && (p.id == param768 || p.id == param1024) {
		return pqc.BackendStandard
	}
	return pqc.BackendLocal
}

// Support reports whether this public key can perform op under current policy.
func (pk *PublicKey) Support(op pqc.Operation) pqc.OperationSupport {
	if pk == nil || !pk.params.valid() {
		return policy.Deny(pqc.ErrInvalidKey)
	}
	backend := pqc.BackendLocal
	if pk.usesStdlib() {
		backend = pqc.BackendStandard
	}
	switch op {
	case pqc.OpEncapsulate:
		return operationPolicy(backend)
	case pqc.OpExportRaw:
		return policy.Allow(backend)
	default:
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
}

// Support reports current key state and policy for op. It does not lease the key.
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
	if sk.destroyed {
		return policy.Deny(pqc.ErrKeyDestroyed)
	}
	if sk.pub == nil {
		return policy.Deny(pqc.ErrInvalidKey)
	}
	backend := pqc.BackendLocal
	if sk.std768 != nil || sk.std1k != nil {
		backend = pqc.BackendStandard
	}
	return keySupport(op, backend, sk.hasSeed)
}

func keySupport(op pqc.Operation, backend pqc.Backend, hasSeed bool) pqc.OperationSupport {
	switch op {
	case pqc.OpExportSeed:
		if !hasSeed {
			return policy.Deny(pqc.ErrNoSeed)
		}
		return policy.Allow(backend)
	case pqc.OpExportExpanded:
		if backend == pqc.BackendStandard {
			return policy.Deny(pqc.ErrKeyNotExportable)
		}
		return policy.Allow(backend)
	case pqc.OpDecapsulate:
		return operationPolicy(backend)
	default:
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
}
