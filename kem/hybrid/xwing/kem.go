package xwing

import "gosuda.org/pqc"

var (
	_ pqc.KEM             = xwingKEM{}
	_ pqc.KEMDecapsulator = (*kemDecapAdapter)(nil)
)

// Security returns the security metadata for X-Wing (MLKEM768-X25519).
func Security() pqc.Security {
	return pqc.Security{
		Category:      pqc.Category3,
		IND:           pqc.INDCCA2,
		Reject:        pqc.RejectMixed,
		ClassicalBits: 128,
		ConstantTime:  true,
		FIPS:          pqc.FIPSHybrid,
		Status:        pqc.StatusFinal,
		Assumptions:   pqc.AssumptionECC | pqc.AssumptionStructuredLattice,
		Attrs:         pqc.AttrHonBindKCT | pqc.AttrHonBindKPK | pqc.AttrMalBindKCT,
	}
}

// KEM returns a pqc.KEM descriptor for X-Wing (MLKEM768-X25519).
func KEM() pqc.KEM {
	return xwingKEM{}
}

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

type xwingKEM struct{}

func (xwingKEM) Name() string                                  { return "MLKEM768-X25519" }
func (xwingKEM) Security() pqc.Security                        { return Security() }
func (xwingKEM) SeedSize() int                                 { return SeedSize }
func (xwingKEM) PublicKeySize() int                            { return PublicKeySize }
func (xwingKEM) CiphertextSize() int                           { return CiphertextSize }
func (xwingKEM) SharedKeySize() int                            { return SharedKeySize }
func (xwingKEM) Support(op pqc.Operation) pqc.OperationSupport { return Support(op) }

func (xwingKEM) ValidatePublicKey(pk []byte) error {
	_, err := ImportPublicKey(pk)
	return err
}

func (xwingKEM) GenerateKey() (pqc.KEMDecapsulator, error) {
	sk, err := GenerateKey()
	if err != nil {
		return nil, err
	}
	return &kemDecapAdapter{sk: sk}, nil
}

func (xwingKEM) ExpandPrivateKey(seed []byte) (pqc.KEMDecapsulator, error) {
	sk, err := ImportSeed(seed)
	if err != nil {
		return nil, err
	}
	return &kemDecapAdapter{sk: sk}, nil
}

func (xwingKEM) Encapsulate(pk []byte) (sharedKey, ciphertext []byte, err error) {
	pub, err := ImportPublicKey(pk)
	if err != nil {
		return nil, nil, err
	}
	return pub.Encapsulate()
}
