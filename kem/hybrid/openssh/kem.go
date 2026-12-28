package openssh

import (
	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/subtleext"
)

var (
	_ pqc.KEM             = opensshKEM{}
	_ pqc.KEMDecapsulator = (*kemDecapAdapter)(nil)
)

// Security returns the security metadata for OpenSSH sntrup761x25519-sha512.
func Security() pqc.Security {
	return pqc.Security{
		Category:      pqc.Category1,
		IND:           pqc.INDCCA2,
		Reject:        pqc.RejectMixed,
		ClassicalBits: 128,
		ConstantTime:  true,
		FIPS:          pqc.FIPSNone,
		Status:        pqc.StatusFinal,
		Assumptions:   pqc.AssumptionECC | pqc.AssumptionStructuredLattice,
		Attrs:         pqc.AttrHonBindKCT | pqc.AttrHonBindKPK,
	}
}

// KEM returns a pqc.KEM descriptor for OpenSSH sntrup761x25519-sha512.
func KEM() pqc.KEM {
	return opensshKEM{}
}

type kemDecapAdapter struct {
	sk *PrivateKey
}

func (a *kemDecapAdapter) PublicKey() []byte {
	if a == nil || a.sk == nil {
		return nil
	}
	return a.sk.PublicKey().Bytes()
}

func (a *kemDecapAdapter) Decapsulate(ciphertext []byte) ([]byte, error) {
	if a == nil || a.sk == nil {
		return nil, pqc.ErrInvalidKey
	}
	return a.sk.Decapsulate(ciphertext)
}

//go:noinline
func (a *kemDecapAdapter) Destroy() {
	if a == nil || a.sk == nil {
		return
	}
	a.sk.Destroy()
}

type opensshKEM struct{}

func (opensshKEM) Name() string           { return "sntrup761x25519-sha512" }
func (opensshKEM) Security() pqc.Security { return Security() }
func (opensshKEM) SeedSize() int          { return SeedSize }
func (opensshKEM) PublicKeySize() int     { return PublicKeySize }
func (opensshKEM) CiphertextSize() int    { return CiphertextSize }
func (opensshKEM) SharedKeySize() int     { return SharedKeySize }

func (opensshKEM) ValidatePublicKey(pk []byte) error {
	_, err := NewPublicKey(pk)
	return err
}

func (opensshKEM) GenerateKey() (pqc.KEMDecapsulator, error) {
	sk, err := GenerateKey()
	if err != nil {
		return nil, err
	}
	return &kemDecapAdapter{sk: sk}, nil
}

func (opensshKEM) ExpandPrivateKey(seed []byte) (pqc.KEMDecapsulator, error) {
	sk, err := NewPrivateKey(seed)
	if err != nil {
		return nil, err
	}
	return &kemDecapAdapter{sk: sk}, nil
}

func (opensshKEM) Encapsulate(pk []byte) (sharedKey, ciphertext []byte, err error) {
	pub, err := NewPublicKey(pk)
	if err != nil {
		return nil, nil, err
	}
	ss := make([]byte, SharedKeySize)
	ct := make([]byte, CiphertextSize)
	if err := pub.EncapsulateTo(ss, ct); err != nil {
		subtleext.ClearBytes(ss)
		return nil, nil, err
	}
	return ss, ct, nil
}
