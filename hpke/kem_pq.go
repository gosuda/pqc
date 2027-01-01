package hpke

import (
	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/policy"
	"gosuda.org/pqc/kem/hybrid/mlkemecdh"
	"gosuda.org/pqc/kem/hybrid/xwing"
	"gosuda.org/pqc/kem/mlkem"
)

var (
	kem512      = mlkemKEM(pqc.KEMIDMLKEM512, mlkem.MLKEM512())
	kem768      = mlkemKEM(pqc.KEMIDMLKEM768, mlkem.MLKEM768())
	kem1024     = mlkemKEM(pqc.KEMIDMLKEM1024, mlkem.MLKEM1024())
	kem768P256  = mlkemECDH(pqc.KEMIDMLKEM768P256, mlkemecdh.MLKEM768P256())
	kem1024P384 = mlkemECDH(pqc.KEMIDMLKEM1024P384, mlkemecdh.MLKEM1024P384())
	kemXWing    = nativeKEM(KEMDesc{
		ID: pqc.KEMIDXWing, Name: "X-Wing", Security: xwing.Security(), PublicKeySize: xwing.PublicKeySize,
		PrivateKeySize: xwing.SeedSize, EncSize: xwing.CiphertextSize, SharedSecretSize: xwing.SharedKeySize,
	}, nativeFactory[*xwing.PublicKey, *xwing.PrivateKey]{xwing.GenerateKey, xwing.ImportSeed, xwing.ImportPublicKey, xwingSupport})
)

func xwingSupport(op pqc.Operation) pqc.OperationSupport {
	s := xwing.Support(op)
	if s.Allowed {
		return s
	}
	switch op {
	case pqc.OpGenerateKey, pqc.OpImportPublicKey, pqc.OpImportSeed, pqc.OpEncapsulate, pqc.OpDecapsulate:
		s.Reason = errHPKEPolicy
	default:
	}
	return s
}

// MLKEM512 returns the ML-KEM-512 KEM extension (0x0040).
func MLKEM512() KEM { return kem512 }

// MLKEM768 returns the draft-ietf-hpke-pq ML-KEM-768 KEM (0x0041).
func MLKEM768() KEM { return kem768 }

// MLKEM1024 returns the draft-ietf-hpke-pq ML-KEM-1024 KEM (0x0042).
func MLKEM1024() KEM { return kem1024 }

// MLKEM768P256 returns the draft-ietf-hpke-pq MLKEM768-P256 KEM (0x0050).
func MLKEM768P256() KEM { return kem768P256 }

// MLKEM1024P384 returns the draft-ietf-hpke-pq MLKEM1024-P384 KEM (0x0051).
func MLKEM1024P384() KEM { return kem1024P384 }

// MLKEM768X25519 returns the draft-ietf-hpke-pq X-Wing KEM (0x647A).
func MLKEM768X25519() KEM { return kemXWing }

// XWing returns the X-Wing KEM.
func XWing() KEM { return kemXWing }

func mlkemKEM(id uint16, p mlkem.Parameters) *kem {
	return nativeKEM(KEMDesc{
		ID: id, Name: p.String(), Security: p.Security(), PublicKeySize: p.PublicKeySize(),
		PrivateKeySize: mlkem.SeedSize, EncSize: p.CiphertextSize(), SharedSecretSize: mlkem.SharedKeySize,
	}, nativeFactory[*mlkem.PublicKey, *mlkem.PrivateKey]{
		func() (*mlkem.PrivateKey, error) { return mlkem.GenerateKey(p) }, p.ImportSeed, p.ImportPublicKey, p.Support,
	})
}

func mlkemECDH(id uint16, p mlkemecdh.Parameters) *kem {
	return nativeKEM(KEMDesc{
		ID: id, Name: p.String(), Security: p.Security(), PublicKeySize: p.PublicKeySize(),
		PrivateKeySize: mlkemecdh.SeedSize, EncSize: p.CiphertextSize(), SharedSecretSize: mlkemecdh.SharedKeySize,
	}, nativeFactory[*mlkemecdh.PublicKey, *mlkemecdh.PrivateKey]{
		func() (*mlkemecdh.PrivateKey, error) { return mlkemecdh.GenerateKey(p) }, p.ImportSeed, p.ImportPublicKey, p.Support,
	})
}

type nativeSecret[P encapsulationKey] interface {
	PublicKey() P
	seededSecret
}

type nativeFactory[P encapsulationKey, S nativeSecret[P]] struct {
	generate func() (S, error)
	private  func([]byte) (S, error)
	public   func([]byte) (P, error)
	support  func(pqc.Operation) pqc.OperationSupport
}

func nativeKEM[P encapsulationKey, S nativeSecret[P]](desc KEMDesc, f nativeFactory[P, S]) *kem {
	return &kem{
		desc:          desc,
		generate:      func() (*privateMaterial, error) { return nativePrivate(f.generate()) },
		importPrivate: func(b []byte) (*privateMaterial, error) { return nativePrivate(f.private(b)) },
		importPublic: func(b []byte) (encapsulationKey, error) {
			pk, err := f.public(b)
			if err != nil {
				return nil, err
			}
			return pk, nil
		},
		support: func(op pqc.Operation) pqc.OperationSupport {
			if op == pqc.OpParseKey || op == pqc.OpImportRaw {
				op = pqc.OpImportSeed
			}
			return f.support(op)
		},
	}
}

func nativePrivate[P encapsulationKey, S nativeSecret[P]](sk S, err error) (*privateMaterial, error) {
	if err != nil || policy.IsNil(sk) {
		return nil, invalidKeyUnless(err)
	}
	return &privateMaterial{public: sk.PublicKey(), native: sk}, nil
}
