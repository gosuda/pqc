// Package suite provides validated Tier 2 conservative serial cascaded sealbox and authbox
// suite factories and opt-in registry entries without coupling the root module to conservative code.
package suite

import (
	"gosuda.org/pqc"
	"gosuda.org/pqc/authbox"
	"gosuda.org/pqc/conservative/kem/frodo"
	"gosuda.org/pqc/conservative/kem/hqc"
	"gosuda.org/pqc/conservative/kem/mceliece"
	"gosuda.org/pqc/conservative/kem/sntrup"
	"gosuda.org/pqc/kem/mlkem"
	"gosuda.org/pqc/registry"
	"gosuda.org/pqc/sealbox"
)

type kemPublicKey interface {
	Bytes() []byte
	Encapsulate() (sharedKey, ciphertext []byte)
}

type kemPrivateKey interface {
	Decapsulate(ciphertext []byte) ([]byte, error)
	Destroy()
}

type kemStageSpec struct {
	name           string
	seedSize       int
	publicKeySize  int
	ciphertextSize int
	sharedKeySize  int
	newPublicKey   func([]byte) (kemPublicKey, error)
	newPrivateKey  func([]byte) (kemPrivateKey, error)
	castPrivateKey func(any) (kemPrivateKey, bool)
	publicKeyOf    func(kemPrivateKey) kemPublicKey
}

func errOrInvalidKey(err error) error {
	if err != nil {
		return err
	}
	return pqc.ErrInvalidKey
}

func (s kemStageSpec) validatePK(pk []byte) error {
	if s.newPublicKey == nil {
		return pqc.ErrInvalidKey
	}
	pub, err := s.newPublicKey(pk)
	if err != nil {
		return err
	}
	if pub == nil {
		return pqc.ErrInvalidKey
	}
	return nil
}

func (s kemStageSpec) derivePK(seed []byte) ([]byte, error) {
	if s.newPrivateKey == nil || s.publicKeyOf == nil {
		return nil, pqc.ErrInvalidKey
	}
	sk, err := s.newPrivateKey(seed)
	if err != nil {
		return nil, err
	}
	if sk == nil {
		return nil, pqc.ErrInvalidKey
	}
	defer sk.Destroy()
	pub := s.publicKeyOf(sk)
	if pub == nil {
		return nil, pqc.ErrInvalidKey
	}
	return pub.Bytes(), nil
}

func (s kemStageSpec) expandSK(seed []byte) (any, error) {
	if s.newPrivateKey == nil {
		return nil, pqc.ErrInvalidKey
	}
	sk, err := s.newPrivateKey(seed)
	if err != nil {
		return nil, err
	}
	if sk == nil {
		return nil, pqc.ErrInvalidKey
	}
	return sk, nil
}

func (s kemStageSpec) destroySK(sk any) {
	if s.castPrivateKey == nil {
		return
	}
	if k, ok := s.castPrivateKey(sk); ok && k != nil {
		k.Destroy()
	}
}

func (s kemStageSpec) encaps(pk []byte) ([]byte, []byte, error) {
	if s.newPublicKey == nil {
		return nil, nil, pqc.ErrInvalidKey
	}
	pub, err := s.newPublicKey(pk)
	if err != nil {
		return nil, nil, err
	}
	if pub == nil {
		return nil, nil, pqc.ErrInvalidKey
	}
	ss, ct := pub.Encapsulate()
	return ss, ct, nil
}

func (s kemStageSpec) decaps(sk any, ct []byte) ([]byte, error) {
	if s.castPrivateKey == nil {
		return nil, pqc.ErrInvalidKey
	}
	k, ok := s.castPrivateKey(sk)
	if !ok || k == nil {
		return nil, pqc.ErrInvalidKey
	}
	return k.Decapsulate(ct)
}

func buildKEMStage(spec kemStageSpec) pqc.StageKEM {
	return pqc.StageKEM{
		Name:              spec.name,
		SeedSize:          spec.seedSize,
		PublicKeySize:     spec.publicKeySize,
		CiphertextSize:    spec.ciphertextSize,
		SharedKeySize:     spec.sharedKeySize,
		ValidatePublicKey: spec.validatePK,
		DerivePublicKey:   spec.derivePK,
		ExpandPrivateKey:  spec.expandSK,
		DestroyPrivateKey: spec.destroySK,
		Encapsulate:       spec.encaps,
		Decapsulate:       spec.decaps,
	}
}

type kemPtrPublicKey[P any] interface {
	*P
	kemPublicKey
}

type kemPtrPrivateKey[S any, PK kemPublicKey] interface {
	*S
	kemPrivateKey
	PublicKey() PK
}

func wrapKEMNewPK[P any, PK kemPtrPublicKey[P]](newPK func([]byte) (PK, error)) func([]byte) (kemPublicKey, error) {
	return func(pk []byte) (kemPublicKey, error) {
		if newPK == nil {
			return nil, pqc.ErrInvalidKey
		}
		pub, err := newPK(pk)
		if err != nil || (*P)(pub) == nil {
			return nil, errOrInvalidKey(err)
		}
		return pub, nil
	}
}

func wrapKEMNewSK[S any, SK interface {
	*S
	kemPrivateKey
}](newSK func([]byte) (SK, error)) func([]byte) (kemPrivateKey, error) {
	return func(seed []byte) (kemPrivateKey, error) {
		if newSK == nil {
			return nil, pqc.ErrInvalidKey
		}
		sk, err := newSK(seed)
		if err != nil || (*S)(sk) == nil {
			return nil, errOrInvalidKey(err)
		}
		return sk, nil
	}
}

func wrapKEMCastSK[S any, SK interface {
	*S
	kemPrivateKey
}]() func(any) (kemPrivateKey, bool) {
	return func(sk any) (kemPrivateKey, bool) {
		k, ok := sk.(SK)
		if !ok || (*S)(k) == nil {
			return nil, false
		}
		return k, true
	}
}

func wrapKEMPublicKeyOf[P, S any, PK kemPtrPublicKey[P], SK kemPtrPrivateKey[S, PK]]() func(kemPrivateKey) kemPublicKey {
	return func(sk kemPrivateKey) kemPublicKey {
		k, ok := sk.(SK)
		if !ok || (*S)(k) == nil {
			return nil
		}
		pub := k.PublicKey()
		if (*P)(pub) == nil {
			return nil
		}
		return pub
	}
}

func makeKEMStage[P, S any, PK kemPtrPublicKey[P], SK kemPtrPrivateKey[S, PK]](
	meta pqc.StageKEM,
	newPK func([]byte) (PK, error),
	newSK func([]byte) (SK, error),
) pqc.StageKEM {
	return buildKEMStage(kemStageSpec{
		name:           meta.Name,
		seedSize:       meta.SeedSize,
		publicKeySize:  meta.PublicKeySize,
		ciphertextSize: meta.CiphertextSize,
		sharedKeySize:  meta.SharedKeySize,
		newPublicKey:   wrapKEMNewPK[P](newPK),
		newPrivateKey:  wrapKEMNewSK[S](newSK),
		castPrivateKey: wrapKEMCastSK[S, SK](),
		publicKeyOf:    wrapKEMPublicKeyOf[P, S, PK, SK](),
	})
}

func mlkem1024Stage() pqc.StageKEM {
	params := mlkem.MLKEM1024()
	return makeKEMStage(
		pqc.StageKEM{
			Name:           params.String(),
			SeedSize:       mlkem.SeedSize,
			PublicKeySize:  params.PublicKeySize(),
			CiphertextSize: params.CiphertextSize(),
			SharedKeySize:  params.SharedKeySize(),
		},
		func(pk []byte) (*mlkem.PublicKey, error) { return mlkem.NewPublicKey(params, pk) },
		func(seed []byte) (*mlkem.PrivateKey, error) { return mlkem.NewPrivateKey(params, seed) },
	)
}

func hqc5Stage() pqc.StageKEM {
	params := hqc.HQC5()
	return makeKEMStage(
		pqc.StageKEM{
			Name:           params.String(),
			SeedSize:       hqc.SeedSize,
			PublicKeySize:  params.PublicKeySize(),
			CiphertextSize: params.CiphertextSize(),
			SharedKeySize:  params.SharedKeySize(),
		},
		func(pk []byte) (*hqc.PublicKey, error) { return hqc.NewPublicKey(params, pk) },
		func(seed []byte) (*hqc.PrivateKey, error) { return hqc.NewPrivateKey(params, seed) },
	)
}

func sntrupStage(params sntrup.Parameters) pqc.StageKEM {
	return makeKEMStage(
		pqc.StageKEM{
			Name:           params.String(),
			SeedSize:       sntrup.SeedSize,
			PublicKeySize:  params.PublicKeySize(),
			CiphertextSize: params.CiphertextSize(),
			SharedKeySize:  params.SharedKeySize(),
		},
		func(pk []byte) (*sntrup.PublicKey, error) { return sntrup.NewPublicKey(params, pk) },
		func(seed []byte) (*sntrup.PrivateKey, error) { return sntrup.NewPrivateKey(params, seed) },
	)
}

func frodo976Stage() pqc.StageKEM {
	params := frodo.FrodoKEM976SHAKE()
	return makeKEMStage(
		pqc.StageKEM{
			Name:           params.String(),
			SeedSize:       params.SeedSize(),
			PublicKeySize:  params.PublicKeySize(),
			CiphertextSize: params.CiphertextSize(),
			SharedKeySize:  params.SharedKeySize(),
		},
		func(pk []byte) (*frodo.PublicKey, error) { return frodo.NewPublicKey(params, pk) },
		func(seed []byte) (*frodo.PrivateKey, error) { return frodo.NewPrivateKey(params, seed) },
	)
}

func mceliece460896Stage() pqc.StageKEM {
	params := mceliece.McEliece460896()
	return makeKEMStage(
		pqc.StageKEM{
			Name:           "Classic-McEliece-460896",
			SeedSize:       mceliece.SeedSize,
			PublicKeySize:  params.PublicKeySize(),
			CiphertextSize: params.CiphertextSize(),
			SharedKeySize:  params.SharedKeySize(),
		},
		func(pk []byte) (*mceliece.PublicKey, error) { return mceliece.NewPublicKey(params, pk) },
		func(seed []byte) (*mceliece.PrivateKey, error) { return mceliece.NewPrivateKey(params, seed) },
	)
}

func validateSuiteMetaMatch(id pqc.SuiteID, spec pqc.SuiteSpec, isAuth bool) (consSuiteMeta, bool) {
	meta, ok := lookupConservativeSuiteCore(uint16(id))
	if !ok || meta.IsAuthBox != isAuth {
		return consSuiteMeta{}, false
	}
	if spec.KEMPKSize != meta.KEMPKSize || spec.EncOrSaltSize != meta.EncOrSaltSize {
		return consSuiteMeta{}, false
	}
	if spec.TagSize != meta.TagSize || uint8(spec.RequiredFlags) != meta.RequiredFlags {
		return consSuiteMeta{}, false
	}
	_, _, _, okOH := computeConsSuiteOverheadCore(meta)
	return meta, okOH
}

func validateSuiteHeaders(meta consSuiteMeta) bool {
	singleOK := validateConsHeaderFlagsCore(meta, consHeaderCheck{
		Version: pqc.WireVersion, Kind: meta.SingleKind, Flags: meta.RequiredFlags, IsStream: false,
	})
	streamOK := validateConsHeaderFlagsCore(meta, consHeaderCheck{
		Version: pqc.WireVersion, Kind: meta.StreamKind, Flags: meta.RequiredFlags, IsStream: true,
	})
	return singleOK && streamOK
}

func validateSuiteStages(meta consSuiteMeta, stages []pqc.StageKEM) bool {
	var dims [2]consStageDims
	if len(stages) < 1 || len(stages) > len(dims) {
		return false
	}
	for i, st := range stages {
		dims[i] = consStageDims{
			SeedSize: st.SeedSize,
			PKSize:   st.PublicKeySize,
			CTSize:   st.CiphertextSize,
			SSSize:   st.SharedKeySize,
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

func validateSuiteConfig(id pqc.SuiteID, spec pqc.SuiteSpec, isAuth bool, stages []pqc.StageKEM) bool {
	meta, ok := validateSuiteMetaMatch(id, spec, isAuth)
	if !ok || !validateSuiteHeaders(meta) {
		return false
	}
	return validateSuiteStages(meta, stages)
}

func buildSealBox(id pqc.SuiteID, stages ...pqc.StageKEM) sealbox.Suite {
	spec, _ := pqc.LookupSuiteSpec(id)
	if !validateSuiteConfig(id, spec, false, stages) {
		return sealbox.Suite{}
	}
	s, _ := sealbox.NewCascadedSuite(spec, spec.ClassicalKEM, spec.AEAD, stages...)
	return s
}

func buildAuthBox(id pqc.SuiteID, stages ...pqc.StageKEM) authbox.Suite {
	spec, _ := pqc.LookupSuiteSpec(id)
	if !validateSuiteConfig(id, spec, true, stages) {
		return authbox.Suite{}
	}
	s, _ := authbox.NewCascadedSuite(spec, spec.SigAlgID, spec.ClassicalKEM, spec.AEAD, stages...)
	return s
}

// SealBoxX448MLKEM1024HQC5 returns provisional 3-stage Cat. 5 suite 0x8111
// (X448 -> ML-KEM-1024 -> HQC-5 -> AEGIS-256-CMT).
func SealBoxX448MLKEM1024HQC5() sealbox.Suite {
	return buildSealBox(pqc.SuiteSealBoxX448MLKEM1024HQC5, mlkem1024Stage(), hqc5Stage())
}

// AuthBoxX448MLKEM1024HQC5 returns provisional 3-stage Cat. 5 authbox suite 0x8211
// (ML-DSA-87+Ed448 + X448 -> ML-KEM-1024 -> HQC-5 -> AEGIS-256-CMT).
func AuthBoxX448MLKEM1024HQC5() authbox.Suite {
	return buildAuthBox(pqc.SuiteAuthBoxMLDSA87Ed448X448MLKEM1024HQC5, mlkem1024Stage(), hqc5Stage())
}

// SealBoxX448SNTRUP1013HQC5 returns provisional 3-stage Cat. 5 suite 0x8112
// (X448 -> sntrup1013 -> HQC-5 -> AEGIS-256-CMT).
func SealBoxX448SNTRUP1013HQC5() sealbox.Suite {
	return buildSealBox(pqc.SuiteSealBoxX448SNTRUP1013HQC5, sntrupStage(sntrup.SNTRUP1013()), hqc5Stage())
}

// AuthBoxX448SNTRUP1013HQC5 returns provisional 3-stage Cat. 5 authbox suite 0x8212
// (ML-DSA-87+Ed448 + X448 -> sntrup1013 -> HQC-5 -> AEGIS-256-CMT).
func AuthBoxX448SNTRUP1013HQC5() authbox.Suite {
	return buildAuthBox(pqc.SuiteAuthBoxMLDSA87Ed448X448SNTRUP1013HQC5, sntrupStage(sntrup.SNTRUP1013()), hqc5Stage())
}

// SealBoxX448Frodo976 returns ISO-frozen 2-stage suite 0x0191
// (X448 -> FrodoKEM-976-SHAKE -> AEGIS-256-CMT).
func SealBoxX448Frodo976() sealbox.Suite {
	return buildSealBox(pqc.SuiteSealBoxX448Frodo976, frodo976Stage())
}

// SealBoxX448SNTRUP761Frodo976 returns ISO-frozen 3-stage suite 0x0192
// (X448 -> sntrup761 -> FrodoKEM-976-SHAKE -> AEGIS-256-CMT).
func SealBoxX448SNTRUP761Frodo976() sealbox.Suite {
	return buildSealBox(pqc.SuiteSealBoxX448SNTRUP761Frodo976, sntrupStage(sntrup.SNTRUP761()), frodo976Stage())
}

// SealBoxX448McEliece460896 returns ISO-frozen 2-stage suite 0x0193
// (X448 -> Classic McEliece 460896 -> AEGIS-256-CMT).
func SealBoxX448McEliece460896() sealbox.Suite {
	return buildSealBox(pqc.SuiteSealBoxX448McEliece460896, mceliece460896Stage())
}

// Suites returns all validated Tier 2 serial cascaded box suites for opt-in registration.
func Suites() []registry.Entry {
	return []registry.Entry{
		registry.FromSealBox(SealBoxX448MLKEM1024HQC5()),
		registry.FromAuthBox(AuthBoxX448MLKEM1024HQC5()),
		registry.FromSealBox(SealBoxX448SNTRUP1013HQC5()),
		registry.FromAuthBox(AuthBoxX448SNTRUP1013HQC5()),
		registry.FromSealBox(SealBoxX448Frodo976()),
		registry.FromSealBox(SealBoxX448SNTRUP761Frodo976()),
		registry.FromSealBox(SealBoxX448McEliece460896()),
	}
}
