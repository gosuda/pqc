package authbox

import (
	"crypto"

	"gosuda.org/pqc"
	"gosuda.org/pqc/sign/slhdsa"
)

// NewSLHDSACascadedSuite constructs Authbox suite 0x44 or 0x45 with a standalone
// SLH-DSA signer and the registered PQ KEM stages, in order.
func NewSLHDSACascadedSuite(id pqc.SuiteID, stages ...pqc.KEM) (Suite, error) {
	switch id {
	case pqc.SuiteAuthBoxSLHDSASHAKE256sX448MLKEM1024HQC5, pqc.SuiteAuthBoxSLHDSASHA2256sX448SNTRUP1277HQC5:
	default:
		return Suite{}, pqc.ErrUnsupportedSuite
	}
	spec, ok := pqc.LookupSuiteSpec(id)
	if !ok {
		return Suite{}, pqc.ErrUnsupportedSuite
	}
	var params slhdsa.Parameters
	switch spec.SigAlgID {
	case pqc.SigIDSLHDSASHAKE256s:
		params = slhdsa.SLHDSASHAKE_256s()
	case pqc.SigIDSLHDSASHA2256s:
		params = slhdsa.SLHDSASHA2_256s()
	default:
		return Suite{}, pqc.ErrUnsupportedSuite
	}
	return newCascadedSuiteWithSigner(cascadedSuiteArgs{
		spec:   spec,
		sd:     slhDSASigner(spec.SigAlgID, params),
		stages: stages,
	})
}

func slhDSASigner(id pqc.SigAlgID, params slhdsa.Parameters) signerDesc {
	return signerDesc{
		id:                id,
		name:              params.String(),
		publicKeySize:     params.PublicKeySize(),
		privateKeySize:    params.SeedSize(),
		signatureSize:     params.SignatureSize(),
		generateKey:       func() (crypto.Signer, error) { return slhdsa.GenerateKey(params) },
		newPublicKey:      func(b []byte) (crypto.PublicKey, error) { return slhdsa.NewPublicKey(params, b) },
		newPrivateKey:     func(b []byte) (crypto.Signer, error) { return slhdsa.NewPrivateKey(params, b) },
		publicKeyBytes:    extractSigPKBytes,
		privateKeyBytes:   extractSigSKBytes,
		destroyPrivateKey: destroySigKey,
		sign:              signRand,
		verify: func(pk crypto.PublicKey, msg, sig []byte, opts *pqc.SignOptions) error {
			k, ok := pk.(*slhdsa.PublicKey)
			if !ok {
				return pqc.ErrInvalidKey
			}
			return slhdsa.Verify(k, msg, sig, opts)
		},
	}
}
