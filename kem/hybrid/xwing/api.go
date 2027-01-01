package xwing

import (
	"crypto"
	"crypto/fips140"
	"crypto/rand"

	"golang.org/x/crypto/curve25519"
	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/policy"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/kem/mlkem"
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
	a, err := pk.encapsulationAdapter()
	if err != nil {
		return nil, err
	}
	return a, nil
}

func (pk *PublicKey) encapsulationAdapter() (encapAdapter, error) {
	if pk == nil || !pk.ok {
		return encapAdapter{}, pqc.ErrInvalidKey
	}
	if fips140.Enabled() {
		return encapAdapter{}, pqc.ErrUnsupportedSuite
	}
	pq, err := pk.pq.AsEncapsulator()
	if err != nil {
		return encapAdapter{}, err
	}
	peer := pk.raw[mlkem.MLKEM768PublicKeySize:]
	return encapAdapter{pk: pk, pq: pq, peer: peer}, nil
}

// AsDecapsulator returns a standard adapter borrowing sk, or nil if no
// corresponding standard encapsulator is available. It does not extend sk's lifetime.
func (sk *PrivateKey) AsDecapsulator() crypto.Decapsulator {
	a, err := sk.PublicKey().encapsulationAdapter()
	if err != nil {
		return nil
	}
	return decapAdapter{sk: sk, enc: a}
}

type encapAdapter struct {
	pk   *PublicKey
	pq   crypto.Encapsulator
	peer []byte
}

func (a encapAdapter) Bytes() []byte {
	raw, _ := a.pk.ExportRaw()
	return raw
}

func (a encapAdapter) Encapsulate() (sharedKey, ciphertext []byte) {
	var seed [32]byte
	_, _ = rand.Read(seed[:])
	defer subtleext.Clear32(&seed)
	var ctX [32]byte
	// Conversion ruled out FIPS enforcement and import rejected low-order
	// points, the only cases that make the standard X25519 operation fail.
	curve25519.ScalarBaseMult(&ctX, &seed)
	ssX, _ := curve25519.X25519(seed[:], a.peer)
	defer subtleext.ClearBytes(ssX)
	ssPQ, ctPQ := a.pq.Encapsulate()
	defer subtleext.ClearBytes(ssPQ)
	ss := make([]byte, SharedKeySize)
	ct := make([]byte, CiphertextSize)
	// Both encapsulators produce precisely the sizes the combiner and packer require.
	combineAndPack(encapResult{ss, ct}, encapResult{ssPQ, ctPQ}, encapResult{ssX, ctX[:]}, a.peer)
	return ss, ct
}

type decapAdapter struct {
	sk  *PrivateKey
	enc encapAdapter
}

func (a decapAdapter) Encapsulator() crypto.Encapsulator { return a.enc }

func (a decapAdapter) Decapsulate(ciphertext []byte) ([]byte, error) {
	return a.sk.Decapsulate(ciphertext)
}
