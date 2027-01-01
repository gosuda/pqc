package openssh

import (
	"crypto"
	"crypto/fips140"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/policy"
)

var (
	_ crypto.Encapsulator = encapAdapter{}
	_ crypto.Decapsulator = decapAdapter{}
)

func executionPolicy() error {
	if fips140.Enforced() {
		return pqc.ErrUnsupportedSuite
	}
	return nil
}

func executionSupport() pqc.OperationSupport {
	if err := executionPolicy(); err != nil {
		return policy.Deny(err)
	}
	return policy.Allow(pqc.BackendMixed)
}

// Support reports whether the KEM can perform op under current policy.
func Support(op pqc.Operation) pqc.OperationSupport {
	switch op {
	case pqc.OpGenerateKey, pqc.OpImportPublicKey, pqc.OpImportSeed, pqc.OpEncapsulate, pqc.OpDecapsulate:
		return executionSupport()
	case pqc.OpExportRaw, pqc.OpExportSeed:
		return policy.Allow(pqc.BackendLocal)
	default:
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
}

// Support reports whether pk can perform op under current policy.
func (pk *PublicKey) Support(op pqc.Operation) pqc.OperationSupport {
	if pk == nil || !pk.ok {
		return policy.Deny(pqc.ErrInvalidKey)
	}
	switch op {
	case pqc.OpEncapsulate:
		return executionSupport()
	case pqc.OpExportRaw:
		return policy.Allow(pqc.BackendLocal)
	default:
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
}

// Support reports the current policy and private key lifetime for op.
func (sk *PrivateKey) Support(op pqc.Operation) pqc.OperationSupport {
	if sk == nil || sk.pub == nil {
		return policy.Deny(pqc.ErrInvalidKey)
	}
	switch op {
	case pqc.OpDecapsulate, pqc.OpExportSeed:
	default:
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed {
		return policy.Deny(pqc.ErrKeyDestroyed)
	}
	if op == pqc.OpExportSeed {
		return policy.Allow(pqc.BackendLocal)
	}
	return executionSupport()
}

// Public returns the corresponding immutable public key.
func (sk *PrivateKey) Public() crypto.PublicKey {
	if pk := sk.PublicKey(); pk != nil {
		return pk
	}
	return nil
}

// AsEncapsulator returns a standard adapter borrowing pk.
// The adapter is unavailable in FIPS mode: X25519 can be
// prohibited in the receiving goroutine, and the interface has no error return.
func (pk *PublicKey) AsEncapsulator() (crypto.Encapsulator, error) {
	if s := pk.Support(pqc.OpEncapsulate); !s.Allowed {
		return nil, s.Reason
	}
	if fips140.Enabled() {
		return nil, pqc.ErrUnsupportedSuite
	}
	return encapAdapter{pk: pk}, nil
}

// AsDecapsulator returns a standard adapter borrowing sk, or nil if no
// corresponding standard encapsulator is available. It does not extend sk's lifetime.
func (sk *PrivateKey) AsDecapsulator() crypto.Decapsulator {
	if _, err := sk.PublicKey().AsEncapsulator(); err != nil {
		return nil
	}
	return decapAdapter{sk: sk}
}

type encapAdapter struct{ pk *PublicKey }

func (a encapAdapter) Bytes() []byte {
	raw, _ := a.pk.ExportRaw()
	return raw
}

// nopanic:allow-stdlib-encapsulator
func (a encapAdapter) Encapsulate() (sharedKey, ciphertext []byte) {
	// Construction checks the immutable key and backend. No caller input
	// or external provider can fail this operation.
	ss, ct, err := a.pk.encapsulate()
	if err != nil {
		panic("pqc: invalid hybrid encapsulator: " + err.Error())
	}
	return ss, ct
}

type decapAdapter struct{ sk *PrivateKey }

func (a decapAdapter) Encapsulator() crypto.Encapsulator {
	return encapAdapter{pk: a.sk.PublicKey()}
}

func (a decapAdapter) Decapsulate(ciphertext []byte) ([]byte, error) {
	return a.sk.Decapsulate(ciphertext)
}
