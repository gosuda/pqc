package cascade

import (
	"crypto/fips140"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/policy"
)

// Support reports the implementation and current execution policy for op on s.
func (s Suite) Support(op pqc.Operation) pqc.OperationSupport {
	if !s.valid() {
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
	switch op {
	case pqc.OpGenerateKey, pqc.OpImportSeed, pqc.OpParseKey:
		return mixedSupport(s.checkStagePolicy(pqc.OpImportSeed))
	case pqc.OpHandshake:
		return mixedSupport(s.handshakePolicy())
	case pqc.OpRekey:
		return mixedSupport(s.checkStagePolicy(pqc.OpEncapsulate, pqc.OpDecapsulate))
	case pqc.OpSeal, pqc.OpOpen, pqc.OpNewWriter, pqc.OpNewReader:
		return policy.Allow(pqc.BackendMixed)
	case pqc.OpExportSeed, pqc.OpExportBinary, pqc.OpMarshalBinary:
		return policy.Allow(pqc.BackendLocal)
	default:
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
}

func mixedSupport(err error) pqc.OperationSupport {
	if err != nil {
		return policy.Deny(err)
	}
	return policy.Allow(pqc.BackendMixed)
}

func (s Suite) handshakePolicy() error {
	if s.isAESGCM() && fips140.Enforced() {
		return pqc.ErrUnsupportedSuite
	}
	return s.checkStagePolicy(pqc.OpGenerateKey, pqc.OpEncapsulate, pqc.OpDecapsulate)
}

type stageSupport interface {
	Support(pqc.Operation) pqc.OperationSupport
}

func (s Suite) checkStagePolicy(ops ...pqc.Operation) error {
	for _, stage := range s.stages {
		query, ok := stage.(stageSupport)
		if !ok {
			continue
		}
		if err := checkOperations(query, ops); err != nil {
			return err
		}
	}
	return nil
}

func checkOperations(query stageSupport, ops []pqc.Operation) error {
	for _, op := range ops {
		support := query.Support(op)
		if support.Allowed {
			continue
		}
		if support.Reason == nil {
			return pqc.ErrUnsupportedSuite
		}
		return support.Reason
	}
	return nil
}

// Support reports supported key operations and the current state of id.
func (id *Identity) Support(op pqc.Operation) pqc.OperationSupport {
	if err := id.checkAlive(); err != nil {
		return policy.Deny(err)
	}
	switch op {
	case pqc.OpHandshake, pqc.OpExportSeed, pqc.OpExportBinary:
		return id.suite.Support(op)
	default:
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
}

// Support reports whether op is available for pk.
func (pk *StaticPublicKey) Support(op pqc.Operation) pqc.OperationSupport {
	if pk == nil || !pk.suite.valid() || len(pk.raw) == 0 {
		return policy.Deny(pqc.ErrInvalidKey)
	}
	if op != pqc.OpMarshalBinary {
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
	return policy.Allow(pqc.BackendLocal)
}
