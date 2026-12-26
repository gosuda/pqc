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

type kemPrivateKey[PK kemPublicKey] interface {
	PublicKey() PK
	Decapsulate(ciphertext []byte) ([]byte, error)
	Destroy()
}

type kemStageSpec[PK kemPublicKey, SK kemPrivateKey[PK]] struct {
	name           string
	seedSize       int
	publicKeySize  int
	ciphertextSize int
	sharedKeySize  int
	newPublicKey   func([]byte) (PK, error)
	newPrivateKey  func([]byte) (SK, error)
}

func buildKEMStage[PK kemPublicKey, SK kemPrivateKey[PK]](spec kemStageSpec[PK, SK]) pqc.StageKEM {
	return pqc.StageKEM{
		Name:           spec.name,
		SeedSize:       spec.seedSize,
		PublicKeySize:  spec.publicKeySize,
		CiphertextSize: spec.ciphertextSize,
		SharedKeySize:  spec.sharedKeySize,
		ValidatePublicKey: func(pk []byte) error {
			_, err := spec.newPublicKey(pk)
			return err
		},
		DerivePublicKey: func(seed []byte) ([]byte, error) {
			sk, err := spec.newPrivateKey(seed)
			if err != nil {
				return nil, err
			}
			defer sk.Destroy()
			return sk.PublicKey().Bytes(), nil
		},
		ExpandPrivateKey: func(seed []byte) (any, error) {
			return spec.newPrivateKey(seed)
		},
		DestroyPrivateKey: func(sk any) {
			if k, ok := sk.(SK); ok {
				k.Destroy()
			}
		},
		Encapsulate: func(pk []byte) ([]byte, []byte, error) {
			pub, err := spec.newPublicKey(pk)
			if err != nil {
				return nil, nil, err
			}
			ss, ct := pub.Encapsulate()
			return ss, ct, nil
		},
		Decapsulate: func(sk any, ct []byte) ([]byte, error) {
			k, ok := sk.(SK)
			if !ok {
				return nil, pqc.ErrInvalidKey
			}
			return k.Decapsulate(ct)
		},
	}
}

func mlkem1024Stage() pqc.StageKEM {
	params := mlkem.MLKEM1024()
	return buildKEMStage(kemStageSpec[*mlkem.PublicKey, *mlkem.PrivateKey]{
		name:           params.String(),
		seedSize:       mlkem.SeedSize,
		publicKeySize:  params.PublicKeySize(),
		ciphertextSize: params.CiphertextSize(),
		sharedKeySize:  params.SharedKeySize(),
		newPublicKey:   func(pk []byte) (*mlkem.PublicKey, error) { return mlkem.NewPublicKey(params, pk) },
		newPrivateKey:  func(seed []byte) (*mlkem.PrivateKey, error) { return mlkem.NewPrivateKey(params, seed) },
	})
}

func hqc5Stage() pqc.StageKEM {
	params := hqc.HQC5()
	return buildKEMStage(kemStageSpec[*hqc.PublicKey, *hqc.PrivateKey]{
		name:           params.String(),
		seedSize:       hqc.SeedSize,
		publicKeySize:  params.PublicKeySize(),
		ciphertextSize: params.CiphertextSize(),
		sharedKeySize:  params.SharedKeySize(),
		newPublicKey:   func(pk []byte) (*hqc.PublicKey, error) { return hqc.NewPublicKey(params, pk) },
		newPrivateKey:  func(seed []byte) (*hqc.PrivateKey, error) { return hqc.NewPrivateKey(params, seed) },
	})
}

func sntrupStage(params sntrup.Parameters) pqc.StageKEM {
	return buildKEMStage(kemStageSpec[*sntrup.PublicKey, *sntrup.PrivateKey]{
		name:           params.String(),
		seedSize:       sntrup.SeedSize,
		publicKeySize:  params.PublicKeySize(),
		ciphertextSize: params.CiphertextSize(),
		sharedKeySize:  params.SharedKeySize(),
		newPublicKey:   func(pk []byte) (*sntrup.PublicKey, error) { return sntrup.NewPublicKey(params, pk) },
		newPrivateKey:  func(seed []byte) (*sntrup.PrivateKey, error) { return sntrup.NewPrivateKey(params, seed) },
	})
}

func frodo976Stage() pqc.StageKEM {
	params := frodo.FrodoKEM976SHAKE()
	return buildKEMStage(kemStageSpec[*frodo.PublicKey, *frodo.PrivateKey]{
		name:           params.String(),
		seedSize:       params.SeedSize(),
		publicKeySize:  params.PublicKeySize(),
		ciphertextSize: params.CiphertextSize(),
		sharedKeySize:  params.SharedKeySize(),
		newPublicKey:   func(pk []byte) (*frodo.PublicKey, error) { return frodo.NewPublicKey(params, pk) },
		newPrivateKey:  func(seed []byte) (*frodo.PrivateKey, error) { return frodo.NewPrivateKey(params, seed) },
	})
}

func mceliece460896Stage() pqc.StageKEM {
	params := mceliece.McEliece460896()
	return buildKEMStage(kemStageSpec[*mceliece.PublicKey, *mceliece.PrivateKey]{
		name:           "Classic-McEliece-460896",
		seedSize:       mceliece.SeedSize,
		publicKeySize:  params.PublicKeySize(),
		ciphertextSize: params.CiphertextSize(),
		sharedKeySize:  params.SharedKeySize(),
		newPublicKey:   func(pk []byte) (*mceliece.PublicKey, error) { return mceliece.NewPublicKey(params, pk) },
		newPrivateKey:  func(seed []byte) (*mceliece.PrivateKey, error) { return mceliece.NewPrivateKey(params, seed) },
	})
}

func buildSealBox(id pqc.SuiteID, stages ...pqc.StageKEM) sealbox.Suite {
	spec, _ := pqc.LookupSuiteSpec(id)
	s, _ := sealbox.NewCascadedSuite(spec, spec.ClassicalKEM, spec.AEAD, stages...)
	return s
}

func buildAuthBox(id pqc.SuiteID, stages ...pqc.StageKEM) authbox.Suite {
	spec, _ := pqc.LookupSuiteSpec(id)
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
