package hpke

import (
	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/policy"
	"gosuda.org/pqc/kem/hybrid/mlkemecdh"
	"gosuda.org/pqc/kem/hybrid/xwing"
	"gosuda.org/pqc/kem/mlkem"
)

// MLKEM512 returns the ML-KEM-512 KEM extension (0x0040).
func MLKEM512() KEM { return kem{id: pqc.KEMIDMLKEM512} }

// MLKEM768 returns the draft-ietf-hpke-pq ML-KEM-768 KEM (0x0041).
func MLKEM768() KEM { return kem{id: pqc.KEMIDMLKEM768} }

// MLKEM1024 returns the draft-ietf-hpke-pq ML-KEM-1024 KEM (0x0042).
func MLKEM1024() KEM { return kem{id: pqc.KEMIDMLKEM1024} }

// MLKEM768P256 returns the draft-ietf-hpke-pq MLKEM768-P256 KEM (0x0050).
func MLKEM768P256() KEM { return kem{id: pqc.KEMIDMLKEM768P256} }

// MLKEM1024P384 returns the draft-ietf-hpke-pq MLKEM1024-P384 KEM (0x0051).
func MLKEM1024P384() KEM { return kem{id: pqc.KEMIDMLKEM1024P384} }

// MLKEM768X25519 returns the draft-ietf-hpke-pq X-Wing KEM (0x647A).
func MLKEM768X25519() KEM { return kem{id: pqc.KEMIDXWing} }

// XWing returns the X-Wing KEM.
func XWing() KEM { return MLKEM768X25519() }

func newPQKEM(id uint16) (KEM, error) {
	switch id {
	case pqc.KEMIDMLKEM512:
		return MLKEM512(), nil
	case pqc.KEMIDMLKEM768:
		return MLKEM768(), nil
	case pqc.KEMIDMLKEM1024:
		return MLKEM1024(), nil
	case pqc.KEMIDMLKEM768P256:
		return MLKEM768P256(), nil
	case pqc.KEMIDMLKEM1024P384:
		return MLKEM1024P384(), nil
	case pqc.KEMIDXWing:
		return MLKEM768X25519(), nil
	default:
		return nil, pqc.ErrUnsupportedSuite
	}
}

func (k kem) mlkemParams() (mlkem.Parameters, bool) {
	switch k.id {
	case pqc.KEMIDMLKEM512:
		return mlkem.MLKEM512(), true
	case pqc.KEMIDMLKEM768:
		return mlkem.MLKEM768(), true
	case pqc.KEMIDMLKEM1024:
		return mlkem.MLKEM1024(), true
	default:
		return mlkem.Parameters{}, false
	}
}

func (k kem) hybridParams() (mlkemecdh.Parameters, bool) {
	switch k.id {
	case pqc.KEMIDMLKEM768P256:
		return mlkemecdh.MLKEM768P256(), true
	case pqc.KEMIDMLKEM1024P384:
		return mlkemecdh.MLKEM1024P384(), true
	default:
		return mlkemecdh.Parameters{}, false
	}
}

func (k kem) nativeName() string {
	if p, ok := k.mlkemParams(); ok {
		return p.String()
	}
	if p, ok := k.hybridParams(); ok {
		return p.String()
	}
	if k.id == pqc.KEMIDXWing {
		return "X-Wing"
	}
	return "hpke-invalid"
}

func (k kem) nativeSecurity() pqc.Security {
	if p, ok := k.mlkemParams(); ok {
		return p.Security()
	}
	if p, ok := k.hybridParams(); ok {
		return p.Security()
	}
	if k.id == pqc.KEMIDXWing {
		return xwing.Security()
	}
	return pqc.Security{}
}

func (k kem) nativeSizes() kemSizesInfo {
	if p, ok := k.mlkemParams(); ok {
		return kemSizesInfo{p.PublicKeySize(), mlkem.SeedSize, p.CiphertextSize(), mlkem.SharedKeySize}
	}
	if p, ok := k.hybridParams(); ok {
		return kemSizesInfo{p.PublicKeySize(), mlkemecdh.SeedSize, p.CiphertextSize(), mlkemecdh.SharedKeySize}
	}
	if k.id == pqc.KEMIDXWing {
		return kemSizesInfo{xwing.PublicKeySize, xwing.SeedSize, xwing.CiphertextSize, xwing.SharedKeySize}
	}
	return kemSizesInfo{}
}

func (k kem) nativeSupport(op pqc.Operation) pqc.OperationSupport {
	if op == pqc.OpParseKey || op == pqc.OpImportRaw {
		op = pqc.OpImportSeed
	}
	if p, ok := k.mlkemParams(); ok {
		return p.Support(op)
	}
	if p, ok := k.hybridParams(); ok {
		return p.Support(op)
	}
	if k.id == pqc.KEMIDXWing {
		return xwingSupport(op)
	}
	return policy.Deny(pqc.ErrUnsupportedSuite)
}

func xwingSupport(op pqc.Operation) pqc.OperationSupport {
	s := xwing.Support(op)
	if !s.Allowed {
		switch op {
		case pqc.OpGenerateKey, pqc.OpImportPublicKey, pqc.OpImportSeed, pqc.OpEncapsulate, pqc.OpDecapsulate:
			s.Reason = hpkePolicyError{}
		default:
		}
	}
	return s
}

func (k kem) generate() (*privateMaterial, error) {
	if d := k.private; d != nil {
		sk, err := d.GenerateKey()
		return customPrivate(d, sk, err)
	}
	if p, ok := k.mlkemParams(); ok {
		return nativeMaterial(mlkem.GenerateKey(p))
	}
	if p, ok := k.hybridParams(); ok {
		return nativeMaterial(mlkemecdh.GenerateKey(p))
	}
	if k.id == pqc.KEMIDXWing {
		return nativeMaterial(xwing.GenerateKey())
	}
	return nil, pqc.ErrUnsupportedSuite
}

func (k kem) importPrivate(b []byte) (*privateMaterial, error) {
	if d := k.private; d != nil {
		sk, err := d.NewPrivateKey(b)
		return customPrivate(d, sk, err)
	}
	if p, ok := k.mlkemParams(); ok {
		return nativeMaterial(p.ImportSeed(b))
	}
	if p, ok := k.hybridParams(); ok {
		return nativeMaterial(p.ImportSeed(b))
	}
	if k.id == pqc.KEMIDXWing {
		return nativeMaterial(xwing.ImportSeed(b))
	}
	return nil, pqc.ErrUnsupportedSuite
}

func (k kem) importPublic(b []byte) (encapsulationKey, error) {
	if d := k.private; d != nil {
		pk, err := d.NewPublicKey(b)
		if err != nil {
			return nil, err
		}
		return validatedEncapsulator(pk, d.PublicKeySize)
	}
	if p, ok := k.mlkemParams(); ok {
		return p.ImportPublicKey(b)
	}
	if p, ok := k.hybridParams(); ok {
		return p.ImportPublicKey(b)
	}
	if k.id == pqc.KEMIDXWing {
		return xwing.ImportPublicKey(b)
	}
	return nil, pqc.ErrUnsupportedSuite
}

type nativeSecret[P encapsulationKey, S any] interface {
	*S
	PublicKey() P
	seededSecret
}

func nativeMaterial[P encapsulationKey, S any, K nativeSecret[P, S]](sk K, err error) (*privateMaterial, error) {
	if err != nil || sk == nil {
		return nil, invalidKeyUnless(err)
	}
	return &privateMaterial{public: sk.PublicKey(), native: sk}, nil
}
