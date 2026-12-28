package mlkemecdh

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

// Name returns the canonical hybrid KEM parameter set name.
func (p Parameters) Name() string {
	return p.String()
}

// SeedSize returns the 32-byte master seed length, or 0 for invalid parameters.
func (p Parameters) SeedSize() int {
	if _, err := p.spec(); err != nil {
		return 0
	}
	return SeedSize
}

// ValidatePublicKey verifies that pk is a valid hybrid public key for p.
func (p Parameters) ValidatePublicKey(pk []byte) error {
	_, err := NewPublicKey(p, pk)
	return err
}

// GenerateKey generates a fresh hybrid decapsulation key implementing pqc.KEMDecapsulator.
func (p Parameters) GenerateKey() (pqc.KEMDecapsulator, error) {
	sk, err := GenerateKey(p)
	if err != nil {
		return nil, err
	}
	return &kemDecapAdapter{sk: sk}, nil
}

// ExpandPrivateKey derives a hybrid decapsulation key from a 32-byte seed.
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
	spec, err := p.spec()
	if err != nil {
		return nil, nil, err
	}
	ss := make([]byte, SharedKeySize)
	ct := make([]byte, spec.ctSize)
	if err := pub.EncapsulateTo(ss, ct); err != nil {
		subtleext.ClearBytes(ss)
		return nil, nil, err
	}
	return ss, ct, nil
}
