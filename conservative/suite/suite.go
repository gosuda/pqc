// Package suite provides validated Tier 2 conservative HPKE KEM adapters, sealbox/authbox
// suite constructors, and opt-in registry entries without coupling the root module to conservative code.
package suite

import (
	"crypto"

	"gosuda.org/pqc"
	"gosuda.org/pqc/authbox"
	"gosuda.org/pqc/conservative/kem/frodohybrid"
	"gosuda.org/pqc/conservative/kem/mceliece"
	"gosuda.org/pqc/conservative/kem/sntruphqc"
	"gosuda.org/pqc/hpke"
	"gosuda.org/pqc/registry"
	"gosuda.org/pqc/sealbox"
)

// KEMSNTRUP761HQC192Draft2025X448 returns the private-use HPKE KEM 0xFF01.
func KEMSNTRUP761HQC192Draft2025X448() hpke.KEM {
	return sntrupHQCKEM(pqc.KEMIDSNTRUP761HQC192Draft2025, sntruphqc.SNTRUP761HQC192Draft2025X448())
}

// KEMSNTRUP1013HQC256Draft2025X448 returns the private-use HPKE KEM 0xFF02.
func KEMSNTRUP1013HQC256Draft2025X448() hpke.KEM {
	return sntrupHQCKEM(pqc.KEMIDSNTRUP1013HQC256Draft2025, sntruphqc.SNTRUP1013HQC256Draft2025X448())
}

// KEMSNTRUP1277HQC256Draft2025X448 returns the private-use HPKE KEM 0xFF03.
func KEMSNTRUP1277HQC256Draft2025X448() hpke.KEM {
	return sntrupHQCKEM(pqc.KEMIDSNTRUP1277HQC256Draft2025, sntruphqc.SNTRUP1277HQC256Draft2025X448())
}

// KEMFrodo976SHAKEX448 returns the private-use HPKE KEM 0xFF10.
func KEMFrodo976SHAKEX448() hpke.KEM {
	return frodoHybridKEM(pqc.KEMIDFrodo976SHAKEX448, frodohybrid.Frodo976SHAKEX448())
}

// KEMSNTRUP761Frodo976SHAKEX448 returns the private-use HPKE KEM 0xFF11.
func KEMSNTRUP761Frodo976SHAKEX448() hpke.KEM {
	return frodoHybridKEM(pqc.KEMIDSNTRUP761Frodo976X448, frodohybrid.SNTRUP761Frodo976SHAKEX448())
}

// KEMMcEliece460896X448 returns the private-use HPKE KEM 0xFF20.
func KEMMcEliece460896X448() hpke.KEM {
	k, err := hpke.NewKEM(hpke.KEMDesc{
		ID:               pqc.KEMIDMcEliece460896X448,
		Name:             "mceliece460896+X448",
		PublicKeySize:    mceliece.McEliece460896().PublicKeySize() + 56,
		PrivateKeySize:   mceliece.SeedSize,
		EncSize:          mceliece.McEliece460896().CiphertextSize() + 56,
		SharedSecretSize: mceliece.SharedKeySize,
		GenerateKey: func() (crypto.Decapsulator, error) {
			ws, err := mceliece.NewWorkspace(mceliece.McEliece460896())
			if err != nil {
				return nil, err
			}
			defer ws.Destroy()
			return mceliece.GenerateHybrid460896X448Key(ws)
		},
		NewPublicKey: func(b []byte) (crypto.Encapsulator, error) {
			return mceliece.NewHybrid460896X448PublicKey(b)
		},
		NewPrivateKey: func(b []byte) (crypto.Decapsulator, error) {
			ws, err := mceliece.NewWorkspace(mceliece.McEliece460896())
			if err != nil {
				return nil, err
			}
			defer ws.Destroy()
			return mceliece.NewHybrid460896X448PrivateKeyFromSeed(ws, b)
		},
		PrivateKeyBytes: func(sk crypto.Decapsulator) ([]byte, error) {
			k, ok := sk.(*mceliece.Hybrid460896X448PrivateKey)
			if !ok {
				return nil, pqc.ErrInvalidKey
			}
			b := k.Bytes()
			if b == nil {
				return nil, pqc.ErrKeyDestroyed
			}
			return b, nil
		},
		DestroyPrivateKey: func(sk crypto.Decapsulator) {
			if k, ok := sk.(*mceliece.Hybrid460896X448PrivateKey); ok {
				k.Destroy()
			}
		},
	})
	if err != nil {
		panic("conservative/suite: invalid mceliece KEM descriptor")
	}
	return k
}

type kemKeyBytesDestroyer interface {
	Bytes() []byte
	Destroy()
}

func extractKEMBytes(sk crypto.Decapsulator) ([]byte, error) {
	k, ok := sk.(kemKeyBytesDestroyer)
	if !ok {
		return nil, pqc.ErrInvalidKey
	}
	b := k.Bytes()
	if b == nil {
		return nil, pqc.ErrKeyDestroyed
	}
	return b, nil
}

func destroyKEMKey(sk crypto.Decapsulator) {
	if k, ok := sk.(kemKeyBytesDestroyer); ok {
		k.Destroy()
	}
}

func sntrupHQCKEM(id uint16, p sntruphqc.Parameters) hpke.KEM {
	k, err := hpke.NewKEM(hpke.KEMDesc{
		ID:                id,
		Name:              p.String(),
		PublicKeySize:     p.PublicKeySize(),
		PrivateKeySize:    p.PrivateKeySize(),
		EncSize:           p.CiphertextSize(),
		SharedSecretSize:  p.SharedKeySize(),
		GenerateKey:       func() (crypto.Decapsulator, error) { return sntruphqc.GenerateKey(p) },
		NewPublicKey:      func(b []byte) (crypto.Encapsulator, error) { return sntruphqc.NewPublicKey(p, b) },
		NewPrivateKey:     func(b []byte) (crypto.Decapsulator, error) { return sntruphqc.NewPrivateKey(p, b) },
		PrivateKeyBytes:   extractKEMBytes,
		DestroyPrivateKey: destroyKEMKey,
	})
	if err != nil {
		panic("conservative/suite: invalid sntruphqc KEM descriptor")
	}
	return k
}

func frodoHybridKEM(id uint16, p frodohybrid.Parameters) hpke.KEM {
	k, err := hpke.NewKEM(hpke.KEMDesc{
		ID:                id,
		Name:              p.String(),
		PublicKeySize:     p.PublicKeySize(),
		PrivateKeySize:    p.PrivateKeySize(),
		EncSize:           p.CiphertextSize(),
		SharedSecretSize:  p.SharedKeySize(),
		GenerateKey:       func() (crypto.Decapsulator, error) { return frodohybrid.GenerateKey(p) },
		NewPublicKey:      func(b []byte) (crypto.Encapsulator, error) { return frodohybrid.NewPublicKey(p, b) },
		NewPrivateKey:     func(b []byte) (crypto.Decapsulator, error) { return frodohybrid.NewPrivateKey(p, b) },
		PrivateKeyBytes:   extractKEMBytes,
		DestroyPrivateKey: destroyKEMKey,
	})
	if err != nil {
		panic("conservative/suite: invalid frodohybrid KEM descriptor")
	}
	return k
}

// SealBoxFrodo976X448AEGIS returns validated suite 0x0181 (ISO-frozen FrodoKEM-976-SHAKE+X448).
func SealBoxFrodo976X448AEGIS() sealbox.Suite {
	return mustSealBox(pqc.SuiteSealBoxFrodo976X448AEGIS, KEMFrodo976SHAKEX448())
}

// SealBoxSNTRUP761Frodo976X448AEGIS returns validated suite 0x0182 (ISO-frozen 3-way twin).
func SealBoxSNTRUP761Frodo976X448AEGIS() sealbox.Suite {
	return mustSealBox(pqc.SuiteSealBoxSNTRUP761Frodo976X448, KEMSNTRUP761Frodo976SHAKEX448())
}

// SealBoxSNTRUP761HQC192Draft2025X448 returns validated provisional suite 0x8101 (Flags |= ProvisionalSpec).
func SealBoxSNTRUP761HQC192Draft2025X448() sealbox.Suite {
	return mustSealBox(pqc.SuiteSealBoxSNTRUP761HQC192Draft2025, KEMSNTRUP761HQC192Draft2025X448())
}

// SealBoxSNTRUP1013HQC256Draft2025X448 returns validated provisional suite 0x8102 (Flags |= ProvisionalSpec).
func SealBoxSNTRUP1013HQC256Draft2025X448() sealbox.Suite {
	return mustSealBox(pqc.SuiteSealBoxSNTRUP1013HQC256Draft2025, KEMSNTRUP1013HQC256Draft2025X448())
}

// SealBoxSNTRUP1277HQC256Draft2025X448 returns validated provisional suite 0x8103 (Flags |= ProvisionalSpec).
func SealBoxSNTRUP1277HQC256Draft2025X448() sealbox.Suite {
	return mustSealBox(pqc.SuiteSealBoxSNTRUP1277HQC256Draft2025, KEMSNTRUP1277HQC256Draft2025X448())
}

// AuthBoxMLDSA65Ed25519SNTRUP761HQC192Draft2025X448 returns validated provisional authbox suite 0x8201.
func AuthBoxMLDSA65Ed25519SNTRUP761HQC192Draft2025X448() authbox.Suite {
	s, err := authbox.NewValidatedSuite(
		pqc.SuiteAuthBoxSNTRUP761HQC192Draft2025,
		KEMSNTRUP761HQC192Draft2025X448(),
		authbox.MLDSA65Ed25519Signer(),
	)
	if err != nil {
		panic("conservative/suite: invalid authbox suite 0x8201")
	}
	return s
}

func mustSealBox(id pqc.SuiteID, kem hpke.KEM) sealbox.Suite {
	s, err := sealbox.NewValidatedSuite(id, kem)
	if err != nil {
		panic("conservative/suite: invalid sealbox suite")
	}
	return s
}

// Suites returns all validated Tier 2 box suites for opt-in registration with registry.Registry.Add.
func Suites() []registry.Entry {
	return []registry.Entry{
		registry.FromSealBox(SealBoxFrodo976X448AEGIS()),
		registry.FromSealBox(SealBoxSNTRUP761Frodo976X448AEGIS()),
		registry.FromSealBox(SealBoxSNTRUP761HQC192Draft2025X448()),
		registry.FromSealBox(SealBoxSNTRUP1013HQC256Draft2025X448()),
		registry.FromSealBox(SealBoxSNTRUP1277HQC256Draft2025X448()),
		registry.FromAuthBox(AuthBoxMLDSA65Ed25519SNTRUP761HQC192Draft2025X448()),
	}
}
