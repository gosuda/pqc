package sdith

import "gosuda.org/pqc"

// Security returns the security metadata for p, or a zero value for invalid parameters.
func (p Parameters) Security() pqc.Security {
	var cat pqc.Category
	var bits int
	switch p.id {
	case sdithID1:
		cat = pqc.Category1
		bits = 128
	case sdithID3:
		cat = pqc.Category3
		bits = 192
	case sdithID5:
		cat = pqc.Category5
		bits = 256
	default:
		return pqc.Security{}
	}
	return pqc.Security{
		Category:      cat,
		IND:           pqc.INDNone,
		Reject:        pqc.RejectExplicit,
		ClassicalBits: bits,
		ConstantTime:  false,
		FIPS:          pqc.FIPSNone,
		Status:        pqc.StatusExperimental,
		Assumptions:   pqc.AssumptionCode,
		Attrs:         pqc.AttrEUFCMA,
	}
}
