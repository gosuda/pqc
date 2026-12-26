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

func mlkem1024Stage() pqc.StageKEM {
	params := mlkem.MLKEM1024()
	return pqc.StageKEM{
		Name:           params.String(),
		SeedSize:       mlkem.SeedSize,
		PublicKeySize:  params.PublicKeySize(),
		CiphertextSize: params.CiphertextSize(),
		SharedKeySize:  params.SharedKeySize(),
		DerivePublicKey: func(seed []byte) ([]byte, error) {
			sk, err := mlkem.NewPrivateKey(params, seed)
			if err != nil {
				return nil, err
			}
			defer sk.Destroy()
			return sk.PublicKey().Bytes(), nil
		},
		ExpandPrivateKey: func(seed []byte) (any, error) {
			return mlkem.NewPrivateKey(params, seed)
		},
		DestroyPrivateKey: func(sk any) {
			if k, ok := sk.(*mlkem.PrivateKey); ok {
				k.Destroy()
			}
		},
		Encapsulate: func(pk []byte) ([]byte, []byte, error) {
			pub, err := mlkem.NewPublicKey(params, pk)
			if err != nil {
				return nil, nil, err
			}
			ss, ct := pub.Encapsulate()
			return ss, ct, nil
		},
		Decapsulate: func(sk any, ct []byte) ([]byte, error) {
			k, ok := sk.(*mlkem.PrivateKey)
			if !ok {
				return nil, pqc.ErrInvalidKey
			}
			return k.Decapsulate(ct)
		},
	}
}

func hqc5Stage() pqc.StageKEM {
	params := hqc.HQC5()
	return pqc.StageKEM{
		Name:           params.String(),
		SeedSize:       hqc.SeedSize,
		PublicKeySize:  params.PublicKeySize(),
		CiphertextSize: params.CiphertextSize(),
		SharedKeySize:  params.SharedKeySize(),
		DerivePublicKey: func(seed []byte) ([]byte, error) {
			sk, err := hqc.NewPrivateKey(params, seed)
			if err != nil {
				return nil, err
			}
			defer sk.Destroy()
			return sk.PublicKey().Bytes(), nil
		},
		ExpandPrivateKey: func(seed []byte) (any, error) {
			return hqc.NewPrivateKey(params, seed)
		},
		DestroyPrivateKey: func(sk any) {
			if k, ok := sk.(*hqc.PrivateKey); ok {
				k.Destroy()
			}
		},
		Encapsulate: func(pk []byte) ([]byte, []byte, error) {
			pub, err := hqc.NewPublicKey(params, pk)
			if err != nil {
				return nil, nil, err
			}
			ss, ct := pub.Encapsulate()
			return ss, ct, nil
		},
		Decapsulate: func(sk any, ct []byte) ([]byte, error) {
			k, ok := sk.(*hqc.PrivateKey)
			if !ok {
				return nil, pqc.ErrInvalidKey
			}
			return k.Decapsulate(ct)
		},
	}
}

func sntrupStage(params sntrup.Parameters) pqc.StageKEM {
	return pqc.StageKEM{
		Name:           params.String(),
		SeedSize:       sntrup.SeedSize,
		PublicKeySize:  params.PublicKeySize(),
		CiphertextSize: params.CiphertextSize(),
		SharedKeySize:  params.SharedKeySize(),
		DerivePublicKey: func(seed []byte) ([]byte, error) {
			sk, err := sntrup.NewPrivateKeyFromSeed(params, seed)
			if err != nil {
				return nil, err
			}
			defer sk.Destroy()
			return sk.PublicKey().Bytes(), nil
		},
		ExpandPrivateKey: func(seed []byte) (any, error) {
			return sntrup.NewPrivateKeyFromSeed(params, seed)
		},
		DestroyPrivateKey: func(sk any) {
			if k, ok := sk.(*sntrup.PrivateKey); ok {
				k.Destroy()
			}
		},
		Encapsulate: func(pk []byte) ([]byte, []byte, error) {
			pub, err := sntrup.NewPublicKey(params, pk)
			if err != nil {
				return nil, nil, err
			}
			ss, ct := pub.Encapsulate()
			return ss, ct, nil
		},
		Decapsulate: func(sk any, ct []byte) ([]byte, error) {
			k, ok := sk.(*sntrup.PrivateKey)
			if !ok {
				return nil, pqc.ErrInvalidKey
			}
			return k.Decapsulate(ct)
		},
	}
}

func frodo976Stage() pqc.StageKEM {
	params := frodo.FrodoKEM976SHAKE()
	return pqc.StageKEM{
		Name:           params.String(),
		SeedSize:       params.SeedSize(),
		PublicKeySize:  params.PublicKeySize(),
		CiphertextSize: params.CiphertextSize(),
		SharedKeySize:  params.SharedKeySize(),
		DerivePublicKey: func(seed []byte) ([]byte, error) {
			sk, err := frodo.NewPrivateKeyFromSeed(params, seed)
			if err != nil {
				return nil, err
			}
			defer sk.Destroy()
			return sk.PublicKey().Bytes(), nil
		},
		ExpandPrivateKey: func(seed []byte) (any, error) {
			return frodo.NewPrivateKeyFromSeed(params, seed)
		},
		DestroyPrivateKey: func(sk any) {
			if k, ok := sk.(*frodo.PrivateKey); ok {
				k.Destroy()
			}
		},
		Encapsulate: func(pk []byte) ([]byte, []byte, error) {
			pub, err := frodo.NewPublicKey(params, pk)
			if err != nil {
				return nil, nil, err
			}
			ss, ct := pub.Encapsulate()
			return ss, ct, nil
		},
		Decapsulate: func(sk any, ct []byte) ([]byte, error) {
			k, ok := sk.(*frodo.PrivateKey)
			if !ok {
				return nil, pqc.ErrInvalidKey
			}
			return k.Decapsulate(ct)
		},
	}
}

func mceliece460896Stage() pqc.StageKEM {
	params := mceliece.McEliece460896()
	return pqc.StageKEM{
		Name:           "Classic-McEliece-460896",
		SeedSize:       mceliece.SeedSize,
		PublicKeySize:  params.PublicKeySize(),
		CiphertextSize: params.CiphertextSize(),
		SharedKeySize:  params.SharedKeySize(),
		DerivePublicKey: func(seed []byte) ([]byte, error) {
			ws, err := mceliece.NewWorkspace(params)
			if err != nil {
				return nil, err
			}
			defer ws.Destroy()
			sk, err := mceliece.NewPrivateKeyFromSeedWithWorkspace(ws, seed)
			if err != nil {
				return nil, err
			}
			defer sk.Destroy()
			return sk.PublicKey().Bytes(), nil
		},
		ExpandPrivateKey: func(seed []byte) (any, error) {
			ws, err := mceliece.NewWorkspace(params)
			if err != nil {
				return nil, err
			}
			defer ws.Destroy()
			return mceliece.NewPrivateKeyFromSeedWithWorkspace(ws, seed)
		},
		DestroyPrivateKey: func(sk any) {
			if k, ok := sk.(*mceliece.PrivateKey); ok {
				k.Destroy()
			}
		},
		Encapsulate: func(pk []byte) ([]byte, []byte, error) {
			pub, err := mceliece.NewPublicKey(params, pk)
			if err != nil {
				return nil, nil, err
			}
			ss, ct := pub.Encapsulate()
			return ss, ct, nil
		},
		Decapsulate: func(sk any, ct []byte) ([]byte, error) {
			k, ok := sk.(*mceliece.PrivateKey)
			if !ok {
				return nil, pqc.ErrInvalidKey
			}
			return k.Decapsulate(ct)
		},
	}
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
