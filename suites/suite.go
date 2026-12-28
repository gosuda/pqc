// Package suites provides validated non-baseline, multi-KEM, and ISO-conservative
// serial cascaded sealbox, authbox, and interactive CascadePQS v2 suite factories
// and opt-in registry entries.
package suites

import (
	"gosuda.org/pqc"
	"gosuda.org/pqc/authbox"
	"gosuda.org/pqc/cascade"
	"gosuda.org/pqc/kem/frodo"
	"gosuda.org/pqc/kem/hqc"
	"gosuda.org/pqc/kem/mceliece"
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

// CascadeHybridAES returns 2-stage Category 5 CascadePQS v2 suite 0x12
// (CPace-decaf448 + ML-KEM-1024 + HKDF-SHA-512 + AES-256-GCM).
func CascadeHybridAES() cascade.Suite {
	return buildCascade(pqc.SuiteCascadeDecaf448MLKEM1024AES256GCM, mlkem.MLKEM1024())
}

// CascadeNonNIST returns 2-stage Category 5 CascadePQS v2 suite 0x22
// (CPace-decaf448 + sntrup1277 + HKDF-SHA-512 + AEGIS-256-CMT).
func CascadeNonNIST() cascade.Suite {
	return buildCascade(pqc.SuiteCascadeDecaf448SNTRUP1277AEGIS256, sntrup.SNTRUP1277())
}

// CascadeConservative returns 3-stage Category 5 CascadePQS v2 suite 0x31
// (CPace-decaf448 + ML-KEM-1024 -> HQC-5 + HKDF-SHA-512 + AEGIS-256-CMT).
func CascadeConservative() cascade.Suite {
	return buildCascade(pqc.SuiteCascadeDecaf448MLKEM1024HQC5AEGIS256, mlkem.MLKEM1024(), hqc.HQC5())
}

// CascadeConservativeNonNIST returns 3-stage Category 5 CascadePQS v2 suite 0x32
// (CPace-decaf448 + sntrup1277 -> HQC-5 + HKDF-SHA-512 + AEGIS-256-CMT).
func CascadeConservativeNonNIST() cascade.Suite {
	return buildCascade(pqc.SuiteCascadeDecaf448SNTRUP1277HQC5AEGIS256, sntrup.SNTRUP1277(), hqc.HQC5())
}

// SealBoxNonNIST returns 2-stage Category 5 sealbox suite 0x43
// (X448 -> sntrup1277 -> AEGIS-256-CMT).
func SealBoxNonNIST() sealbox.Suite {
	return buildSealBox(pqc.SuiteSealBoxX448SNTRUP1277AEGIS256, sntrup.SNTRUP1277())
}

// SealBoxConservative returns 3-stage Category 5 sealbox suite 0x44
// (X448 -> ML-KEM-1024 -> HQC-5 -> AEGIS-256-CMT).
func SealBoxConservative() sealbox.Suite {
	return buildSealBox(pqc.SuiteSealBoxX448MLKEM1024HQC5, mlkem.MLKEM1024(), hqc.HQC5())
}

// SealBoxSNTRUP1277HQC5 returns 3-stage Category 5 sealbox suite 0x45
// (X448 -> sntrup1277 -> HQC-5 -> AEGIS-256-CMT).
func SealBoxSNTRUP1277HQC5() sealbox.Suite {
	return buildSealBox(pqc.SuiteSealBoxX448SNTRUP1277HQC5, sntrup.SNTRUP1277(), hqc.HQC5())
}

// SealBoxFrodo976 returns ISO-frozen 2-stage sealbox suite 0x46
// (X448 -> FrodoKEM-976-SHAKE -> AEGIS-256-CMT).
func SealBoxFrodo976() sealbox.Suite {
	return buildSealBox(pqc.SuiteSealBoxX448Frodo976, frodo.FrodoKEM976SHAKE())
}

// SealBoxSNTRUP761Frodo976 returns ISO-frozen 3-stage sealbox suite 0x47
// (X448 -> sntrup761 -> FrodoKEM-976-SHAKE -> AEGIS-256-CMT).
func SealBoxSNTRUP761Frodo976() sealbox.Suite {
	return buildSealBox(pqc.SuiteSealBoxX448SNTRUP761Frodo976, sntrup.SNTRUP761(), frodo.FrodoKEM976SHAKE())
}

// SealBoxMcEliece460896 returns ISO-frozen 2-stage sealbox suite 0x48
// (X448 -> Classic McEliece 460896 -> AEGIS-256-CMT).
func SealBoxMcEliece460896() sealbox.Suite {
	return buildSealBox(pqc.SuiteSealBoxX448McEliece460896, mceliece.McEliece460896())
}

// AuthBoxHybridFIPS returns 2-stage Category 5 hybrid-signature authbox suite 0x83
// (ML-DSA-87+Ed448 + P-521 -> ML-KEM-1024 -> XAES-256-GCM-CTX).
func AuthBoxHybridFIPS() authbox.Suite {
	return buildAuthBox(pqc.SuiteAuthBoxMLDSA87Ed448P521MLKEM1024, mlkem.MLKEM1024())
}

// AuthBoxConservative returns 3-stage Category 5 authbox suite 0x84
// (ML-DSA-87+Ed448 + X448 -> ML-KEM-1024 -> HQC-5 -> AEGIS-256-CMT).
func AuthBoxConservative() authbox.Suite {
	return buildAuthBox(pqc.SuiteAuthBoxMLDSA87Ed448X448MLKEM1024HQC5, mlkem.MLKEM1024(), hqc.HQC5())
}

// AuthBoxSNTRUP1277HQC5 returns 3-stage Category 5 authbox suite 0x85
// (ML-DSA-87+Ed448 + X448 -> sntrup1277 -> HQC-5 -> AEGIS-256-CMT).
func AuthBoxSNTRUP1277HQC5() authbox.Suite {
	return buildAuthBox(pqc.SuiteAuthBoxMLDSA87Ed448X448SNTRUP1277HQC5, sntrup.SNTRUP1277(), hqc.HQC5())
}

// All returns all 13 validated non-baseline cascade, sealbox, and authbox
// suites for opt-in registry registration.
func All() []registry.Entry {
	return []registry.Entry{
		registry.FromCascade(CascadeHybridAES()),
		registry.FromCascade(CascadeNonNIST()),
		registry.FromCascade(CascadeConservative()),
		registry.FromCascade(CascadeConservativeNonNIST()),
		registry.FromSealBox(SealBoxNonNIST()),
		registry.FromSealBox(SealBoxConservative()),
		registry.FromSealBox(SealBoxSNTRUP1277HQC5()),
		registry.FromSealBox(SealBoxFrodo976()),
		registry.FromSealBox(SealBoxSNTRUP761Frodo976()),
		registry.FromSealBox(SealBoxMcEliece460896()),
		registry.FromAuthBox(AuthBoxHybridFIPS()),
		registry.FromAuthBox(AuthBoxConservative()),
		registry.FromAuthBox(AuthBoxSNTRUP1277HQC5()),
	}
}
