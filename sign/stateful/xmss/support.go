package xmss

import (
	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/policy"
	"gosuda.org/pqc/sign/stateful"
	"gosuda.org/pqc/sign/stateful/internal/statecore"
)

// Support reports key creation, public-key import, and GPQS opening (OpParseKey).
func (p Parameters) Support(op pqc.Operation) pqc.OperationSupport {
	if !p.valid() {
		return policy.Deny(pqc.ErrInvalidInput)
	}
	switch op {
	case pqc.OpImportPublicKey:
		return policy.Allow(pqc.BackendLocal)
	case pqc.OpGenerateKey, pqc.OpParseKey:
		if err := statecore.PrivateOperation(); err != nil {
			return policy.Deny(err)
		}
		return policy.Allow(pqc.BackendMixed)
	default:
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
}

// Support reports public-key export and signature verification for pk.
func (pk *PublicKey) Support(op pqc.Operation) pqc.OperationSupport {
	if pk == nil || !pk.ok {
		return policy.Deny(pqc.ErrInvalidKey)
	}
	switch op {
	case pqc.OpExportRaw, pqc.OpVerify:
		return policy.Allow(pqc.BackendLocal)
	default:
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
}

// Support reports signing availability without consulting the store. The store
// may still reject a reservation, for example if the lease was fenced.
func (sk *PrivateKey) Support(op pqc.Operation) pqc.OperationSupport {
	switch op {
	case pqc.OpSign:
		if _, err := sk.activeLease(); err != nil {
			return policy.Deny(err)
		}
		return policy.Allow(pqc.BackendLocal)
	case pqc.OpExportRaw, pqc.OpExportSeed, pqc.OpExportExpanded, pqc.OpExportBinary:
		return policy.Deny(pqc.ErrKeyNotExportable)
	default:
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
}

func (sk *PrivateKey) activeLease() ([16]byte, error) {
	if sk == nil {
		return [16]byte{}, pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed {
		return [16]byte{}, pqc.ErrKeyDestroyed
	}
	if sk.store == nil || sk.pub == nil {
		return [16]byte{}, pqc.ErrInvalidKey
	}
	if err := statecore.PrivateOperation(); err != nil {
		return [16]byte{}, err
	}
	if statecore.ForkDetected(sk.createdPID) {
		return [16]byte{}, stateful.ErrForkDetected
	}
	return sk.leaseID, nil
}
