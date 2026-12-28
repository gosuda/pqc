package frodo

import (
	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/subtleext"
)

var (
	_ pqc.KEM             = Parameters{}
	_ pqc.KEMDecapsulator = (*kemDecapAdapter)(nil)
)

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

// ValidatePublicKey verifies that pk is a valid FrodoKEM public key for p.
func (p Parameters) ValidatePublicKey(pk []byte) error {
	_, err := NewPublicKey(p, pk)
	return err
}

// GenerateKey generates a fresh FrodoKEM decapsulation key implementing pqc.KEMDecapsulator.
func (p Parameters) GenerateKey() (pqc.KEMDecapsulator, error) {
	sk, err := GenerateKey(p)
	if err != nil {
		return nil, err
	}
	return &kemDecapAdapter{sk: sk}, nil
}

// ExpandPrivateKey derives a FrodoKEM decapsulation key from a deterministic keygen seed.
func (p Parameters) ExpandPrivateKey(seed []byte) (pqc.KEMDecapsulator, error) {
	sk, err := NewPrivateKey(p, seed)
	if err != nil {
		return nil, err
	}
	return &kemDecapAdapter{sk: sk}, nil
}

// Encapsulate generates a fresh shared secret and ciphertext for the encoded public key pk.
func (p Parameters) Encapsulate(pk []byte) (sharedKey, ciphertext []byte, err error) {
	pub, err := NewPublicKey(p, pk)
	if err != nil {
		return nil, nil, err
	}
	ss := make([]byte, p.lenSS)
	ct := make([]byte, p.ctBytes)
	if err := pub.EncapsulateTo(ss, ct); err != nil {
		subtleext.ClearBytes(ss)
		return nil, nil, err
	}
	return ss, ct, nil
}
