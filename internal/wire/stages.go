package wire

import (
	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/policy"
)

// MatchesKEMStages checks the advertised algorithm and dimensions of each PQ
// stage in wire order. The caller remains responsible for trusting the KEM
// implementation it supplies, including its implementation of Name.
func MatchesKEMStages(spec pqc.SuiteSpec, stages []pqc.KEM) bool {
	if len(stages) == 0 || len(stages)+1 != int(spec.StageCount) {
		return false
	}
	if len(stages) == 2 && !matchesStage(stages[1], "HQC-5", kemSizes{32, 7237, 14421}) {
		return false
	}
	switch spec.ID {
	case pqc.SuiteCascadeDecaf448SNTRUP1277AEGIS256, pqc.SuiteCascadeDecaf448SNTRUP1277HQC5AEGIS256,
		pqc.SuiteSealBoxX448SNTRUP1277AEGIS256, pqc.SuiteSealBoxX448SNTRUP1277HQC5,
		pqc.SuiteAuthBoxMLDSA87Ed448X448SNTRUP1277, pqc.SuiteAuthBoxSLHDSASHA2256sX448SNTRUP1277HQC5:
		return matchesStage(stages[0], "sntrup1277", kemSizes{32, 2067, 1847})
	case pqc.SuiteCascadeDecaf448MLKEM1024AEGIS256, pqc.SuiteCascadeP521MLKEM1024AES256GCM,
		pqc.SuiteCascadeDecaf448MLKEM1024AES256GCM, pqc.SuiteCascadeDecaf448MLKEM1024HQC5AES256GCM,
		pqc.SuiteSealBoxX448MLKEM1024AEGIS256, pqc.SuiteSealBoxP521MLKEM1024XAES256GCM, pqc.SuiteSealBoxX448MLKEM1024HQC5,
		pqc.SuiteAuthBoxMLDSA87Ed448X448MLKEM1024, pqc.SuiteAuthBoxMLDSA87P521MLKEM1024,
		pqc.SuiteAuthBoxMLDSA87Ed448P521MLKEM1024, pqc.SuiteAuthBoxSLHDSASHAKE256sX448MLKEM1024HQC5:
		return matchesStage(stages[0], "ML-KEM-1024", kemSizes{64, 1568, 1568})
	case pqc.SuiteSecretBoxAEGIS256CMT, pqc.SuiteSecretBoxXAES256GCMCTX, pqc.SuiteSecretBoxXChaCha20CTX, pqc.SuiteSecretBoxAES256GCMSIVDetCTX:
		return false
	}
	return false
}

type kemSizes struct{ seed, pk, ct int }

func matchesStage(k pqc.KEM, name string, size kemSizes) bool {
	return !policy.IsNil(k) && k.Name() == name && k.SeedSize() == size.seed && k.PublicKeySize() == size.pk &&
		k.CiphertextSize() == size.ct && k.SharedKeySize() == 32
}
