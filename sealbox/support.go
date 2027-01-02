package sealbox

import (
	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/boxaead"
	"gosuda.org/pqc/internal/policy"
)

// Support reports runtime policy for a suite operation without performing it.
func (s Suite) Support(op pqc.Operation) pqc.OperationSupport {
	if !s.valid() {
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
	switch op {
	case pqc.OpGenerateKey, pqc.OpParseKey:
		seed := s.kemSupport(pqc.OpImportSeed)
		if !seed.Allowed {
			return seed
		}
		return mergeSupport(seed, s.kemSupport(pqc.OpImportPublicKey))
	case pqc.OpImportPublicKey:
		return s.kemSupport(op)
	case pqc.OpMarshalBinary, pqc.OpExportBinary:
		return policy.Allow(pqc.BackendLocal)
	case pqc.OpSeal, pqc.OpNewWriter:
		return s.envelopeSupport(pqc.OpEncapsulate)
	case pqc.OpOpen, pqc.OpNewReader:
		return s.envelopeSupport(pqc.OpDecapsulate)
	default:
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
}

func mergeSupport(a, b pqc.OperationSupport) pqc.OperationSupport {
	if !b.Allowed {
		return b
	}
	if a.Backend != b.Backend {
		return policy.Allow(pqc.BackendMixed)
	}
	return a
}

func (s Suite) envelopeSupport(op pqc.Operation) pqc.OperationSupport {
	if err := boxaead.CheckRuntimeSupport(s.prof.AEAD); err != nil {
		return policy.Deny(err)
	}
	return s.kemSupport(op)
}

func (s Suite) kemSupport(op pqc.Operation) pqc.OperationSupport {
	// Wire processing and transcript derivation are local. P-521 uses crypto/ecdh.
	result := policy.Allow(pqc.BackendLocal)
	if s.prof.Classical == pqc.ClassicalKEMP521 {
		result.Backend = pqc.BackendMixed
	}
	for _, stage := range s.prof.Stages {
		result = mergeSupport(result, policy.StageSupport(stage, op))
		if !result.Allowed {
			return result
		}
	}
	return result
}

// Support reports availability of public key encoding or encryption with pk.
func (pk *PublicKey) Support(op pqc.Operation) pqc.OperationSupport {
	if pk == nil || !pk.suite.valid() || pk.raw == nil {
		return policy.Deny(pqc.ErrInvalidKey)
	}
	switch op {
	case pqc.OpMarshalBinary, pqc.OpSeal, pqc.OpNewWriter:
		return pk.suite.Support(op)
	default:
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
}

// Support reports current key state and availability of private key export or decryption.
func (sk *PrivateKey) Support(op pqc.Operation) pqc.OperationSupport {
	if err := sk.checkAlive(); err != nil {
		return policy.Deny(err)
	}
	switch op {
	case pqc.OpExportBinary, pqc.OpOpen, pqc.OpNewReader:
		return sk.suite.Support(op)
	default:
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
}

// Support reports whether p can be exported without copying any key bytes.
func (p *PSK) Support(op pqc.Operation) pqc.OperationSupport {
	if err := p.checkAlive(); err != nil {
		return policy.Deny(err)
	}
	if op != pqc.OpExportRaw {
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
	return policy.Allow(pqc.BackendLocal)
}

// Support reports whether the bound keys can start a PSK-authenticated writer.
func (e PSKEncryptor) Support(op pqc.Operation) pqc.OperationSupport {
	if op != pqc.OpNewWriter {
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
	if err := e.psk.checkAlive(); err != nil {
		return policy.Deny(err)
	}
	return e.key.Support(op)
}

// Support reports whether the bound keys can start a PSK-authenticated reader.
func (d PSKDecryptor) Support(op pqc.Operation) pqc.OperationSupport {
	if op != pqc.OpNewReader {
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
	if err := d.psk.checkAlive(); err != nil {
		return policy.Deny(err)
	}
	return d.key.Support(op)
}

func (p *PSK) checkAlive() error {
	if p == nil {
		return pqc.ErrInvalidKey
	}
	p.mu.RLock()
	defer p.mu.RUnlock()
	return p.checkAliveLocked()
}

// +checklocksread:p.mu
func (p *PSK) checkAliveLocked() error {
	if p.destroyed {
		return pqc.ErrKeyDestroyed
	}
	if len(p.raw) < MinPSKSize {
		return pqc.ErrInvalidKey
	}
	return nil
}
