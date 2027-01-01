package hpke

import "gosuda.org/pqc"

func combineHPKESecurity(kemSec pqc.Security, kdf kdfAlgorithm, aead aeadAlgorithm) pqc.Security {
	sec := kemSec
	sec.Reject = pqc.RejectExplicit
	sec.SymmetricBits = aead.KeySize() * 8
	sec.CommitBits = 0
	sec.Assumptions |= pqc.AssumptionSymmetric
	sec.Attrs &^= pqc.AttrCMT4
	if aead.isExportOnly() {
		sec.Attrs &^= pqc.AttrINTCTXT
	} else {
		sec.IND = pqc.INDCCA3
		sec.Attrs |= pqc.AttrINTCTXT
	}
	if sec.SymmetricBits == 128 || kdf.ID() == pqc.KDFIDSHAKE128 || kdf.ID() == pqc.KDFIDTurboSHAKE128 {
		if sec.Category > pqc.Category1 {
			sec.Category = pqc.Category1
		}
		if sec.ClassicalBits > 128 {
			sec.ClassicalBits = 128
		}
	}
	sec.FIPS = min(sec.FIPS, kdf.fipsMode(), aead.fipsMode())
	return sec
}

// Security returns the effective security metadata for s combining KEM, KDF, and AEAD
// security properties, or a zero value for a nil or uninitialized Sender.
func (s *Sender) Security() pqc.Security {
	if s == nil || s.ctx == nil {
		return pqc.Security{}
	}
	return s.ctx.sec
}

// Security returns the effective security metadata for r combining KEM, KDF, and AEAD
// security properties, or a zero value for a nil or uninitialized Recipient.
func (r *Recipient) Security() pqc.Security {
	if r == nil || r.ctx == nil {
		return pqc.Security{}
	}
	return r.ctx.sec
}
