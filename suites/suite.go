// Package suites provides opt-in Cascade, SealBox, and AuthBox suites.
package suites

import (
	"gosuda.org/pqc"
	"gosuda.org/pqc/authbox"
	"gosuda.org/pqc/cascade"
	"gosuda.org/pqc/kem/hqc"
	"gosuda.org/pqc/kem/mlkem"
	"gosuda.org/pqc/kem/sntrup"
	"gosuda.org/pqc/registry"
	"gosuda.org/pqc/sealbox"
)

func suiteSizesMatchMeta(spec pqc.SuiteSpec, meta consSuiteMeta) bool {
	return spec.KEMPKSize == meta.KEMPKSize &&
		spec.EncOrSaltSize == meta.EncOrSaltSize &&
		spec.TagSize == meta.TagSize &&
		spec.SigPKSize == meta.SigPKSize &&
		spec.SigSKSize == meta.SigSKSize &&
		spec.SigSize == meta.SigSize
}

func validateSuiteMetaMatch(id pqc.SuiteID, spec pqc.SuiteSpec, family pqc.Family) (consSuiteMeta, bool) {
	meta, ok := lookupConservativeSuiteCore(uint16(id))
	if !ok || spec.Family != family || meta.Family != uint8(family) || meta.IsAuthBox != (family == pqc.FamilyAuthBox) {
		return consSuiteMeta{}, false
	}
	if int(spec.StageCount) != meta.StageCount || spec.ClassicalKEM.PublicKeySize() != meta.ClassicalPKSize {
		return consSuiteMeta{}, false
	}
	if !suiteSizesMatchMeta(spec, meta) {
		return consSuiteMeta{}, false
	}
	_, _, _, okOH := computeConsSuiteOverheadCore(meta)
	return meta, okOH
}

func validateSuiteHeaders(meta consSuiteMeta) bool {
	if meta.Family == consFamilyCascade {
		xxOK := validateConsHeaderCore(meta, consHeaderCheck{
			Version: pqc.WireVersion, Family: meta.Family, Mode: uint8(pqc.ModeXX), SuiteID: meta.SuiteID,
		})
		ikOK := validateConsHeaderCore(meta, consHeaderCheck{
			Version: pqc.WireVersion, Family: meta.Family, Mode: uint8(pqc.ModeIK), SuiteID: meta.SuiteID,
		})
		return xxOK && ikOK
	}
	return validateBoxSuiteHeaders(meta)
}

func validateBoxSuiteHeaders(meta consSuiteMeta) bool {
	singleOK := validateConsHeaderCore(meta, consHeaderCheck{
		Version: pqc.WireVersion, Family: meta.Family, Mode: uint8(pqc.ModeSingle), SuiteID: meta.SuiteID,
	})
	streamOK := validateConsHeaderCore(meta, consHeaderCheck{
		Version: pqc.WireVersion, Family: meta.Family, Mode: uint8(pqc.ModeStream), SuiteID: meta.SuiteID,
	})
	if !singleOK || !streamOK {
		return false
	}
	if meta.IsAuthBox {
		return validateConsHeaderCore(meta, consHeaderCheck{
			Version: pqc.WireVersion, Family: meta.Family, Mode: uint8(pqc.ModeStreamDelegate), SuiteID: meta.SuiteID,
		})
	}
	singlePSK := validateConsHeaderCore(meta, consHeaderCheck{
		Version: pqc.WireVersion, Family: meta.Family, Mode: uint8(pqc.ModeSinglePSK), SuiteID: meta.SuiteID,
	})
	streamPSK := validateConsHeaderCore(meta, consHeaderCheck{
		Version: pqc.WireVersion, Family: meta.Family, Mode: uint8(pqc.ModeStreamPSK), SuiteID: meta.SuiteID,
	})
	return singlePSK && streamPSK
}

func validateSuiteStages(meta consSuiteMeta, stages []pqc.KEM) bool {
	var dims [2]consStageDims
	if len(stages) < 1 || len(stages) > len(dims) {
		return false
	}
	for i, st := range stages {
		if st == nil {
			return false
		}
		dims[i] = consStageDims{
			SeedSize: st.SeedSize(),
			PKSize:   st.PublicKeySize(),
			CTSize:   st.CiphertextSize(),
			SSSize:   st.SharedKeySize(),
		}
	}
	if _, _, okSlice := validateConsStagesSliceCore(meta, dims[:len(stages)]); !okSlice {
		return false
	}
	if len(stages) == 1 {
		_, ok2 := validateCons2StageLayoutCore(meta, dims[0])
		return ok2
	}
	_, ok3 := validateCons3StageLayoutCore(meta, dims[0], dims[1])
	return ok3
}

func validateSuiteConfig(id pqc.SuiteID, spec pqc.SuiteSpec, family pqc.Family, stages []pqc.KEM) bool {
	meta, ok := validateSuiteMetaMatch(id, spec, family)
	if !ok || !validateSuiteHeaders(meta) {
		return false
	}
	return validateSuiteStages(meta, stages)
}

func buildCascade(id pqc.SuiteID, stages ...pqc.KEM) cascade.Suite {
	spec, ok := pqc.LookupSuiteSpec(id)
	if !ok || !validateSuiteConfig(id, spec, pqc.FamilyCascade, stages) {
		return cascade.Suite{}
	}
	s, _ := cascade.NewSuite(id, stages...)
	return s
}

func buildSealBox(id pqc.SuiteID, stages ...pqc.KEM) sealbox.Suite {
	spec, ok := pqc.LookupSuiteSpec(id)
	if !ok || !validateSuiteConfig(id, spec, pqc.FamilySealBox, stages) {
		return sealbox.Suite{}
	}
	s, _ := sealbox.NewCascadedSuite(id, stages...)
	return s
}

func buildAuthBox(id pqc.SuiteID, stages ...pqc.KEM) authbox.Suite {
	spec, ok := pqc.LookupSuiteSpec(id)
	if !ok || !validateSuiteConfig(id, spec, pqc.FamilyAuthBox, stages) {
		return authbox.Suite{}
	}
	s, _ := authbox.NewCascadedSuite(id, stages...)
	return s
}

func buildSLHAuthBox(id pqc.SuiteID, stages ...pqc.KEM) authbox.Suite {
	spec, ok := pqc.LookupSuiteSpec(id)
	if !ok || !validateSuiteConfig(id, spec, pqc.FamilyAuthBox, stages) {
		return authbox.Suite{}
	}
	s, _ := authbox.NewSLHDSACascadedSuite(id, stages...)
	return s
}

// CascadeAlternative returns Cascade suite 0x23
// (CPace-decaf448 + sntrup1277 + HKDF-SHA-512 + AEGIS-256-CMT).
func CascadeAlternative() cascade.Suite {
	return buildCascade(pqc.SuiteCascadeDecaf448SNTRUP1277AEGIS256, sntrup.SNTRUP1277())
}

// CascadeConservative returns Cascade suite 0x24
// (CPace-decaf448 + ML-KEM-1024 -> HQC-5 + HKDF-SHA-512 + AES-256-GCM).
func CascadeConservative() cascade.Suite {
	return buildCascade(pqc.SuiteCascadeDecaf448MLKEM1024HQC5AES256GCM, mlkem.MLKEM1024(), hqc.HQC5())
}

// CascadeConservativeAlt returns Cascade suite 0x25
// (CPace-decaf448 + sntrup1277 -> HQC-5 + HKDF-SHA-512 + AEGIS-256-CMT).
func CascadeConservativeAlt() cascade.Suite {
	return buildCascade(pqc.SuiteCascadeDecaf448SNTRUP1277HQC5AEGIS256, sntrup.SNTRUP1277(), hqc.HQC5())
}

// CascadeHybridAES returns Cascade suite 0x26
// (CPace-decaf448 + ML-KEM-1024 + HKDF-SHA-512 + AES-256-GCM).
func CascadeHybridAES() cascade.Suite {
	return buildCascade(pqc.SuiteCascadeDecaf448MLKEM1024AES256GCM, mlkem.MLKEM1024())
}

// SealBoxAlternative returns SealBox suite 0x33
// (X448 -> sntrup1277 -> AEGIS-256-CMT).
func SealBoxAlternative() sealbox.Suite {
	return buildSealBox(pqc.SuiteSealBoxX448SNTRUP1277AEGIS256, sntrup.SNTRUP1277())
}

// SealBoxConservative returns SealBox suite 0x34
// (X448 -> ML-KEM-1024 -> HQC-5 -> XAES-256-GCM-CTX).
func SealBoxConservative() sealbox.Suite {
	return buildSealBox(pqc.SuiteSealBoxX448MLKEM1024HQC5, mlkem.MLKEM1024(), hqc.HQC5())
}

// SealBoxConservativeAlt returns SealBox suite 0x35
// (X448 -> sntrup1277 -> HQC-5 -> AEGIS-256-CMT).
func SealBoxConservativeAlt() sealbox.Suite {
	return buildSealBox(pqc.SuiteSealBoxX448SNTRUP1277HQC5, sntrup.SNTRUP1277(), hqc.HQC5())
}

// AuthBoxAlternative returns AuthBox suite 0x43
// (ML-DSA-87+Ed448 + X448 -> sntrup1277 -> AEGIS-256-CMT).
func AuthBoxAlternative() authbox.Suite {
	return buildAuthBox(pqc.SuiteAuthBoxMLDSA87Ed448X448SNTRUP1277, sntrup.SNTRUP1277())
}

// AuthBoxConservative returns AuthBox suite 0x44
// (SLH-DSA-SHAKE-256s + X448 -> ML-KEM-1024 -> HQC-5 -> XAES-256-GCM-CTX).
func AuthBoxConservative() authbox.Suite {
	return buildSLHAuthBox(pqc.SuiteAuthBoxSLHDSASHAKE256sX448MLKEM1024HQC5, mlkem.MLKEM1024(), hqc.HQC5())
}

// AuthBoxConservativeAlt returns AuthBox suite 0x45
// (SLH-DSA-SHA2-256s + X448 -> sntrup1277 -> HQC-5 -> AEGIS-256-CMT).
func AuthBoxConservativeAlt() authbox.Suite {
	return buildSLHAuthBox(pqc.SuiteAuthBoxSLHDSASHA2256sX448SNTRUP1277HQC5, sntrup.SNTRUP1277(), hqc.HQC5())
}

// AuthBoxHybridAES returns AuthBox suite 0x46
// (ML-DSA-87+Ed448 + P-521 -> ML-KEM-1024 -> XAES-256-GCM-CTX).
func AuthBoxHybridAES() authbox.Suite {
	return buildAuthBox(pqc.SuiteAuthBoxMLDSA87Ed448P521MLKEM1024, mlkem.MLKEM1024())
}

// All returns the eleven opt-in suites for registry registration.
func All() []registry.Entry {
	return []registry.Entry{
		registry.FromCascade(CascadeAlternative()),
		registry.FromCascade(CascadeConservative()),
		registry.FromCascade(CascadeConservativeAlt()),
		registry.FromCascade(CascadeHybridAES()),
		registry.FromSealBox(SealBoxAlternative()),
		registry.FromSealBox(SealBoxConservative()),
		registry.FromSealBox(SealBoxConservativeAlt()),
		registry.FromAuthBox(AuthBoxAlternative()),
		registry.FromAuthBox(AuthBoxConservative()),
		registry.FromAuthBox(AuthBoxConservativeAlt()),
		registry.FromAuthBox(AuthBoxHybridAES()),
	}
}
