package hpke

import (
	"crypto/fips140"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/policy"
)

// Support reports whether the established sender can seal messages or export
// secrets. It does not use a sequence number or change the context.
func (s *Sender) Support(op pqc.Operation) pqc.OperationSupport {
	if s == nil {
		return policy.Deny(pqc.ErrInvalidKey)
	}
	return s.ctx.support(op, pqc.OpSeal)
}

// Support reports whether the established recipient can open messages or
// export secrets. It does not use a sequence number or change the context.
func (r *Recipient) Support(op pqc.Operation) pqc.OperationSupport {
	if r == nil {
		return policy.Deny(pqc.ErrInvalidKey)
	}
	return r.ctx.support(op, pqc.OpOpen)
}

func (c *hpkeCtx) support(op, messageOp pqc.Operation) pqc.OperationSupport {
	if c == nil {
		return policy.Deny(pqc.ErrInvalidKey)
	}
	c.mu.Lock()
	defer c.mu.Unlock()
	if c.destroyed {
		return policy.Deny(pqc.ErrKeyDestroyed)
	}
	switch op {
	case messageOp:
		if err := c.checkAEADReadyLocked(); err != nil {
			return policy.Deny(err)
		}
		if !c.delegatedLocked() {
			if code, ok := canStepHPKESeqCore(c.seqStateLocked()); !ok {
				return policy.Deny(mapHPKESeqErr(code))
			}
		}
	case pqc.OpExport:
	default:
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
	if c.delegatedLocked() {
		return policy.Allow(pqc.BackendStandard)
	}
	return policy.Allow(pqc.BackendLocal)
}

// +checklocks:c.mu
func (c *hpkeCtx) delegatedLocked() bool {
	return c.stdSender != nil || c.stdRecipient != nil
}

// +checklocks:c.mu
func (c *hpkeCtx) messagePolicyLocked() error {
	if fips140.Enforced() && (!c.delegatedLocked() || c.aead.ID() == aeadIDChaCha20Poly1305) {
		return hpkePolicyError{}
	}
	return nil
}
