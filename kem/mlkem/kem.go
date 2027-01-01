package mlkem

import "gosuda.org/pqc"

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
	raw, _ := a.sk.PublicKey().ExportRaw()
	return raw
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

// ValidatePublicKey verifies that pk is a valid canonical FIPS 203 encapsulation key for p.
func (p Parameters) ValidatePublicKey(pk []byte) error {
	spec, err := p.spec()
	if err != nil {
		return err
	}
	if len(pk) != spec.pkSize {
		return pqc.ErrInvalidKey
	}
	_, _, err = initPublicKeyStdlib(p, spec, pk)
	return err
}

// GenerateKey generates a fresh ML-KEM decapsulation key implementing pqc.KEMDecapsulator.
func (p Parameters) GenerateKey() (pqc.KEMDecapsulator, error) {
	sk, err := GenerateKey(p)
	if err != nil {
		return nil, err
	}
	return &kemDecapAdapter{sk: sk}, nil
}

// ExpandPrivateKey derives an ML-KEM decapsulation key from a 64-byte FIPS 203 seed.
func (p Parameters) ExpandPrivateKey(seed []byte) (pqc.KEMDecapsulator, error) {
	sk, err := p.ImportSeed(seed)
	if err != nil {
		return nil, err
	}
	return &kemDecapAdapter{sk: sk}, nil
}

// Encapsulate generates a fresh shared secret and ciphertext for the encoded encapsulation key pk.
func (p Parameters) Encapsulate(pk []byte) (sharedKey, ciphertext []byte, err error) {
	if support := p.Support(pqc.OpEncapsulate); !support.Allowed {
		return nil, nil, support.Reason
	}
	pub, err := p.ImportPublicKey(pk)
	if err != nil {
		return nil, nil, err
	}
	return pub.Encapsulate()
}
