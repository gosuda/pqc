package sntrup

import (
	"crypto"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/policy"
)

var (
	_ pqc.KEM             = Parameters{}
	_ pqc.KEMDecapsulator = (*kemDecapAdapter)(nil)
	_ crypto.Encapsulator = encapAdapter{}
	_ crypto.Decapsulator = decapAdapter{}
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

// ValidatePublicKey verifies that pk is a valid canonical Streamlined NTRU Prime public key for p.
func (p Parameters) ValidatePublicKey(pk []byte) error {
	_, err := p.ImportPublicKey(pk)
	return err
}

// GenerateKey generates a fresh Streamlined NTRU Prime decapsulation key implementing pqc.KEMDecapsulator.
func (p Parameters) GenerateKey() (pqc.KEMDecapsulator, error) {
	sk, err := GenerateKey(p)
	if err != nil {
		return nil, err
	}
	return &kemDecapAdapter{sk: sk}, nil
}

// ExpandPrivateKey derives a Streamlined NTRU Prime decapsulation key from a 32-byte seed.
func (p Parameters) ExpandPrivateKey(seed []byte) (pqc.KEMDecapsulator, error) {
	sk, err := p.ImportSeed(seed)
	if err != nil {
		return nil, err
	}
	return &kemDecapAdapter{sk: sk}, nil
}

// Encapsulate generates a fresh shared secret and ciphertext for the encoded public key pk.
func (p Parameters) Encapsulate(pk []byte) (sharedKey, ciphertext []byte, err error) {
	pub, err := p.ImportPublicKey(pk)
	if err != nil {
		return nil, nil, err
	}
	return pub.Encapsulate()
}

// Support reports the operations implemented for this parameter set.
func (p Parameters) Support(op pqc.Operation) pqc.OperationSupport {
	if !p.valid() {
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
	switch op {
	case pqc.OpGenerateKey, pqc.OpImportPublicKey, pqc.OpImportSeed, pqc.OpImportExpandedKey, pqc.OpEncapsulate, pqc.OpDecapsulate, pqc.OpExportRaw, pqc.OpExportSeed, pqc.OpExportExpanded:
		return policy.Allow(pqc.BackendLocal)
	default:
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
}

// Support reports the operations available for pk.
func (pk *PublicKey) Support(op pqc.Operation) pqc.OperationSupport {
	if pk == nil || !pk.ok {
		return policy.Deny(pqc.ErrInvalidKey)
	}
	switch op {
	case pqc.OpEncapsulate, pqc.OpExportRaw:
		return policy.Allow(pqc.BackendLocal)
	default:
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
}

// Support reports the operations available for sk, including its exportable representations.
func (sk *PrivateKey) Support(op pqc.Operation) pqc.OperationSupport {
	if sk == nil || sk.pub == nil {
		return policy.Deny(pqc.ErrInvalidKey)
	}
	switch op {
	case pqc.OpDecapsulate, pqc.OpExportSeed, pqc.OpExportExpanded:
	default:
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed {
		return policy.Deny(pqc.ErrKeyDestroyed)
	}
	if op == pqc.OpExportSeed && !sk.hasSeed {
		return policy.Deny(pqc.ErrNoSeed)
	}
	return policy.Allow(pqc.BackendLocal)
}

// Public returns the corresponding immutable public key.
func (sk *PrivateKey) Public() crypto.PublicKey {
	if pk := sk.PublicKey(); pk != nil {
		return pk
	}
	return nil
}

// AsEncapsulator adapts a valid public key to the standard KEM interface.
func (pk *PublicKey) AsEncapsulator() (crypto.Encapsulator, error) {
	if support := pk.Support(pqc.OpEncapsulate); !support.Allowed {
		return nil, support.Reason
	}
	return encapAdapter{pk: pk}, nil
}

// AsDecapsulator borrows sk for the standard KEM interface. Destroying sk also
// disables decapsulation through the adapter. An uninitialized key has no adapter.
func (sk *PrivateKey) AsDecapsulator() crypto.Decapsulator {
	if support := sk.PublicKey().Support(pqc.OpEncapsulate); !support.Allowed {
		return nil
	}
	return decapAdapter{sk: sk}
}

type encapAdapter struct{ pk *PublicKey }

func (a encapAdapter) Bytes() []byte {
	raw, _ := a.pk.ExportRaw()
	return raw
}

func (a encapAdapter) Encapsulate() (sharedKey, ciphertext []byte) {
	// The adapter is only constructed for valid immutable keys, and no
	// caller-controlled input or external provider can fail this operation.
	sharedKey, ciphertext, _ = a.pk.Encapsulate()
	return sharedKey, ciphertext
}

type decapAdapter struct{ sk *PrivateKey }

func (a decapAdapter) Encapsulator() crypto.Encapsulator {
	return encapAdapter{pk: a.sk.PublicKey()}
}

func (a decapAdapter) Decapsulate(ciphertext []byte) ([]byte, error) {
	return a.sk.Decapsulate(ciphertext)
}
