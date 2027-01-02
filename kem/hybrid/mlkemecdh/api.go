package mlkemecdh

import (
	"crypto"
	"crypto/ecdh"
	"crypto/fips140"
	"crypto/rand"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/policy"
	"gosuda.org/pqc/internal/subtleext"
)

var (
	_ crypto.Encapsulator = encapAdapter{}
	_ crypto.Decapsulator = decapAdapter{}
)

func hybridBackend() pqc.Backend {
	if fips140.Enabled() {
		return pqc.BackendStandard
	}
	return pqc.BackendMixed
}

// Support reports whether the parameter set can perform op under current policy.
func (p Parameters) Support(op pqc.Operation) pqc.OperationSupport {
	if _, err := p.spec(); err != nil {
		return policy.Deny(err)
	}
	switch op {
	case pqc.OpGenerateKey, pqc.OpImportPublicKey, pqc.OpImportSeed, pqc.OpEncapsulate, pqc.OpDecapsulate:
		return policy.Allow(hybridBackend())
	case pqc.OpExportRaw, pqc.OpExportSeed:
		return policy.Allow(pqc.BackendLocal)
	default:
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
}

// Support reports whether pk can perform op under current policy.
func (pk *PublicKey) Support(op pqc.Operation) pqc.OperationSupport {
	if pk.rawBytes() == nil {
		return policy.Deny(pqc.ErrInvalidKey)
	}
	switch op {
	case pqc.OpEncapsulate:
		return policy.Allow(hybridBackend())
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
	return policy.Allow(hybridBackend())
}

// Public returns the corresponding immutable public key.
func (sk *PrivateKey) Public() crypto.PublicKey {
	if pk := sk.PublicKey(); pk != nil {
		return pk
	}
	return nil
}

// AsEncapsulator returns a standard adapter borrowing pk. It is unavailable
// in FIPS mode, where delegated ECDH key generation can report errors
// that crypto.Encapsulator has no way to return. Use Encapsulate there.
func (pk *PublicKey) AsEncapsulator() (crypto.Encapsulator, error) {
	a, err := pk.encapsulationAdapter()
	if err != nil {
		return nil, err
	}
	return a, nil
}

func (pk *PublicKey) encapsulationAdapter() (encapAdapter, error) {
	target, err := pk.encapsulationTarget()
	if err != nil {
		return encapAdapter{}, err
	}
	if fips140.Enabled() {
		return encapAdapter{}, pqc.ErrUnsupportedSuite
	}
	pq, err := target.pq.AsEncapsulator()
	if err != nil {
		return encapAdapter{}, err
	}
	return encapAdapter{pk: pk, pq: pq, target: target}, nil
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
	pk     *PublicKey
	pq     crypto.Encapsulator
	target encapTarget
}

func (a encapAdapter) Bytes() []byte {
	raw, _ := a.pk.ExportRaw()
	return raw
}

func (a encapAdapter) Encapsulate() (sharedKey, ciphertext []byte) {
	eph := generateAdapterEphemeral(a.target.id)
	// Import validated the peer on the same curve, excluding infinity.
	ssT, _ := eph.ECDH(a.target.t)
	defer subtleext.ClearBytes(ssT)
	ssPQ, ctPQ := a.pq.Encapsulate()
	defer subtleext.ClearBytes(ssPQ)
	ss := make([]byte, SharedKeySize)
	ct := make([]byte, a.target.spec.ctSize)
	// Both encapsulators produce precisely the sizes the combiner and packer require.
	a.target.combineAndPack(encapResult{ss, ct}, encapResult{ssPQ, ctPQ}, encapResult{ssT, eph.PublicKey().Bytes()})
	return ss, ct
}

// generateAdapterEphemeral rejection-samples a scalar from the standard RNG.
// NewPrivateKey validates the exact-width scalar on the selected NIST curve;
// its only rejection is a candidate outside [1, order).
func generateAdapterEphemeral(id paramID) *ecdh.PrivateKey {
	curve := ecdh.P256()
	var seed [48]byte
	defer subtleext.ClearBytes(seed[:])
	raw := seed[:32]
	if id == param1024P384 {
		curve = ecdh.P384()
		raw = seed[:]
	}
	for {
		_, _ = rand.Read(raw)
		if eph, err := curve.NewPrivateKey(raw); err == nil {
			return eph
		}
	}
}

type decapAdapter struct {
	sk  *PrivateKey
	enc encapAdapter
}

func (a decapAdapter) Encapsulator() crypto.Encapsulator { return a.enc }

func (a decapAdapter) Decapsulate(ciphertext []byte) ([]byte, error) {
	return a.sk.Decapsulate(ciphertext)
}
