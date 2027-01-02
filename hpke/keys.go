package hpke

import (
	"bytes"
	"crypto"
	stdhpke "crypto/hpke"
	"crypto/subtle"
	"sync"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/policy"
	"gosuda.org/pqc/internal/subtleext"
)

// PublicKey is an immutable HPKE encapsulation key. Bytes returns its raw HPKE encoding.
type PublicKey interface {
	KEM() KEM
	Bytes() []byte
	Encapsulator() crypto.Encapsulator
	publicKeyInterop
}

type publicKeyInterop interface {
	Equal(crypto.PublicKey) bool
	ToStdlibHPKEKey() (stdhpke.PublicKey, error)
	Support(pqc.Operation) pqc.OperationSupport
	hpkePublicKey() *publicKey
}

// PrivateKey is an HPKE decapsulation key. Bytes returns its HPKE encoding,
// which for X25519 may differ from the input to NewPrivateKey. Destroy releases
// the key and wipes owned native material, but cannot wipe borrowed or standard-library keys.
type PrivateKey interface {
	KEM() KEM
	Bytes() ([]byte, error)
	PublicKey() PublicKey
	Destroy()
	privateKeyInterop
}

type privateKeyInterop interface {
	Equal(crypto.PrivateKey) bool
	ToStdlibHPKEKey() (stdhpke.PrivateKey, error)
	Support(pqc.Operation) pqc.OperationSupport
	hpkePrivateKey() *privateKey
}

type encapsulationKey interface {
	ExportRaw() ([]byte, error)
	Encapsulate() ([]byte, []byte, error)
}

type standardEncapsulator struct {
	crypto.Encapsulator
	raw []byte
}

func validatedEncapsulator(pk crypto.Encapsulator, size int) (encapsulationKey, error) {
	if policy.IsNil(pk) {
		return nil, pqc.ErrInvalidKey
	}
	raw := pk.Bytes()
	if len(raw) != size {
		return nil, pqc.ErrInvalidKey
	}
	return standardEncapsulator{pk, bytes.Clone(raw)}, nil
}

func (e standardEncapsulator) ExportRaw() ([]byte, error) { return bytes.Clone(e.raw), nil }
func (e standardEncapsulator) Encapsulate() ([]byte, []byte, error) {
	ss, ct := e.Encapsulator.Encapsulate()
	return ss, ct, nil
}

type seededSecret interface {
	Decapsulate([]byte) ([]byte, error)
	ExportSeed() ([]byte, error)
	Destroy()
}

type privateMaterial struct {
	public        encapsulationKey
	native        seededSecret
	custom        crypto.Decapsulator
	customBytes   func(crypto.Decapsulator) ([]byte, error)
	customDestroy func(crypto.Decapsulator)
}

func customPrivate(desc *KEMDesc, sk crypto.Decapsulator, err error) (*privateMaterial, error) {
	if err != nil {
		return nil, err
	}
	if policy.IsNil(sk) {
		return nil, pqc.ErrInvalidKey
	}
	m := &privateMaterial{custom: sk, customBytes: desc.PrivateKeyBytes, customDestroy: desc.DestroyPrivateKey}
	m.public, err = validatedEncapsulator(sk.Encapsulator(), desc.PublicKeySize)
	if err != nil {
		m.destroy()
		return nil, err
	}
	return m, nil
}

func (m *privateMaterial) decapsulate(enc []byte) ([]byte, error) {
	if native := m.native; native != nil {
		return native.Decapsulate(enc)
	}
	if custom := m.custom; custom != nil {
		return custom.Decapsulate(enc)
	}
	return nil, pqc.ErrInvalidKey
}

type publicKey struct {
	kem kem
	enc encapsulationKey
	std stdhpke.PublicKey
}

func (pk *publicKey) hpkePublicKey() *publicKey { return pk }

func concretePublicKey(key PublicKey) *publicKey {
	if policy.IsNil(key) {
		return nil
	}
	return key.hpkePublicKey()
}

func (pk *publicKey) check() error {
	if pk == nil || pk.kem.ID() == 0 || (pk.enc == nil && pk.std == nil) {
		return pqc.ErrInvalidKey
	}
	return nil
}

func (pk *publicKey) KEM() KEM {
	if pk.check() != nil {
		return nil
	}
	return pk.kem
}

func (pk *publicKey) Bytes() []byte {
	if pk == nil {
		return nil
	}
	if enc := pk.enc; enc != nil {
		b, _ := enc.ExportRaw()
		return b
	}
	if std := pk.std; std != nil {
		return std.Bytes()
	}
	return nil
}

// Encapsulator returns an adapter when the underlying primitive offers one
// under the current policy, or nil otherwise.
func (pk *publicKey) Encapsulator() crypto.Encapsulator {
	if pk.check() != nil {
		return nil
	}
	if e, ok := pk.enc.(standardEncapsulator); ok {
		return e.Encapsulator
	}
	if e, ok := pk.enc.(interface {
		AsEncapsulator() (crypto.Encapsulator, error)
	}); ok {
		enc, _ := e.AsEncapsulator()
		return enc
	}
	return nil
}

func (pk *publicKey) Equal(x crypto.PublicKey) bool {
	other, ok := x.(*publicKey)
	return ok && pk.check() == nil && other.check() == nil && pk.kem.ID() == other.kem.ID() && bytes.Equal(pk.Bytes(), other.Bytes())
}

func (pk *publicKey) encapsulate() ([]byte, []byte, error) {
	if pk == nil || pk.kem.ID() == 0 || pk.enc == nil {
		return nil, nil, pqc.ErrInvalidKey
	}
	ss, ct, err := pk.enc.Encapsulate()
	if err != nil {
		return nil, nil, err
	}
	if len(ss) != pk.kem.SharedSecretSize() || len(ct) != pk.kem.EncSize() {
		subtleext.ClearBytes(ss)
		return nil, nil, pqc.ErrInvalidKey
	}
	return ss, ct, nil
}

// callbackLifetime is only present on privately registered KEMs. A callback
// takes its lease before releasing the read lock and returns it after use.
type callbackLifetime struct {
	inFlight   sync.WaitGroup
	destroying sync.WaitGroup
}

func (l *callbackLifetime) finishDestroy(m *privateMaterial) {
	defer l.destroying.Done()
	l.inFlight.Wait()
	m.destroy()
}

//go:noinline
func (m *privateMaterial) destroy() {
	if m == nil {
		return
	}
	if native := m.native; native != nil {
		native.Destroy()
		m.native = nil
	}
	if custom := m.custom; custom != nil {
		if f := m.customDestroy; f != nil {
			f(custom) // zeroize:callback-destroy
		} else if d, ok := custom.(interface{ Destroy() }); ok {
			d.Destroy()
		}
		m.custom = nil
	}
}

type privateKey struct {
	mu sync.RWMutex
	// +checklocks:mu
	destroyed bool
	kem       kem
	pub       *publicKey
	// +checklocks:mu
	dec *privateMaterial
	// +checklocks:mu
	std stdhpke.PrivateKey
	// +checklocks:mu
	stdExportable bool
	// +checklocks:mu
	external *callbackLifetime
}

func (sk *privateKey) hpkePrivateKey() *privateKey { return sk }

func concretePrivateKey(key PrivateKey) *privateKey {
	if policy.IsNil(key) {
		return nil
	}
	return key.hpkePrivateKey()
}

func (sk *privateKey) KEM() KEM {
	if sk == nil || sk.kem.ID() == 0 {
		return nil
	}
	return sk.kem
}

func (sk *privateKey) PublicKey() PublicKey {
	if sk == nil || sk.pub == nil {
		return nil
	}
	return sk.pub
}

func (sk *privateKey) Bytes() ([]byte, error) {
	if sk == nil {
		return nil, pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	if err := sk.checkAliveLocked(); err != nil {
		sk.mu.RUnlock()
		return nil, err
	}
	if std := sk.std; std != nil {
		exportable := sk.stdExportable
		sk.mu.RUnlock()
		if !exportable {
			return nil, pqc.ErrKeyNotExportable
		}
		return std.Bytes()
	}
	mat := sk.dec
	if l := sk.external; l != nil {
		l.inFlight.Add(1)
		sk.mu.RUnlock()
		defer l.inFlight.Done()
	} else {
		defer sk.mu.RUnlock()
	}
	out, err := mat.exportBytes()
	if err != nil {
		subtleext.ClearBytes(out)
		return nil, err
	}
	if len(out) != sk.kem.PrivateKeySize() {
		subtleext.ClearBytes(out)
		return nil, pqc.ErrInvalidKey
	}
	return out, nil
}

func (m *privateMaterial) exportBytes() ([]byte, error) {
	if m == nil {
		return nil, pqc.ErrInvalidKey
	}
	if native := m.native; native != nil {
		return native.ExportSeed()
	}
	if f := m.customBytes; f != nil {
		return f(m.custom)
	}
	return nil, pqc.ErrKeyNotExportable
}

func (sk *privateKey) checkAlive() error {
	if sk == nil || sk.kem.ID() == 0 || sk.pub == nil {
		return pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if err := sk.checkAliveLocked(); err != nil {
		return err
	}
	return nil
}

// +checklocksread:sk.mu
func (sk *privateKey) checkAliveLocked() error {
	if sk == nil {
		return pqc.ErrInvalidKey
	}
	if sk.destroyed {
		return pqc.ErrKeyDestroyed
	}
	if sk.dec == nil && sk.std == nil {
		return pqc.ErrInvalidKey
	}
	return nil
}

func (sk *privateKey) decapsulate(enc []byte) ([]byte, error) {
	if sk == nil || sk.kem.ID() == 0 {
		return nil, pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	if err := sk.checkAliveLocked(); err != nil {
		sk.mu.RUnlock()
		return nil, err
	}
	mat := sk.dec
	if mat == nil {
		sk.mu.RUnlock()
		return nil, pqc.ErrUnsupportedSuite
	}
	if len(enc) != sk.kem.EncSize() {
		sk.mu.RUnlock()
		return nil, pqc.ErrInvalidCiphertext
	}
	if l := sk.external; l != nil {
		l.inFlight.Add(1)
		sk.mu.RUnlock()
		defer l.inFlight.Done()
	} else {
		defer sk.mu.RUnlock()
	}
	ss, err := mat.decapsulate(enc)
	if err != nil {
		return nil, err
	}
	if len(ss) != sk.kem.SharedSecretSize() {
		subtleext.ClearBytes(ss)
		return nil, pqc.ErrInvalidCiphertext
	}
	return ss, nil
}

func (sk *privateKey) Destroy() {
	if sk == nil {
		return
	}
	sk.mu.Lock()
	l := sk.external
	if sk.destroyed {
		sk.mu.Unlock()
		if l != nil {
			l.destroying.Wait()
		}
		return
	}
	mat := sk.dec
	sk.dec = nil
	sk.std = nil
	sk.destroyed = true
	if l != nil {
		l.destroying.Add(1)
		sk.mu.Unlock()
		l.finishDestroy(mat)
		return
	}
	defer sk.mu.Unlock()
	mat.destroy()
}

func (sk *privateKey) Equal(x crypto.PrivateKey) bool {
	other, ok := x.(*privateKey)
	if !ok || sk == nil || other == nil || sk.kem.ID() == 0 || sk.kem.ID() != other.kem.ID() {
		return false
	}
	if sk == other {
		return sk.checkAlive() == nil
	}
	a, err := sk.Bytes()
	if err != nil {
		return false
	}
	defer subtleext.ClearBytes(a)
	b, err := other.Bytes()
	if err != nil {
		return false
	}
	defer subtleext.ClearBytes(b)
	return subtle.ConstantTimeCompare(a, b) == 1
}

func (pk *publicKey) Support(op pqc.Operation) pqc.OperationSupport {
	if pk.check() != nil {
		return policy.Deny(pqc.ErrInvalidKey)
	}
	if op == pqc.OpExportRaw && pk.std != nil {
		return policy.Allow(pqc.BackendStandard)
	}
	if op != pqc.OpExportRaw && (op != pqc.OpEncapsulate || pk.std != nil) {
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
	return pk.kem.operationSupport(op)
}

func (sk *privateKey) Support(op pqc.Operation) pqc.OperationSupport {
	if sk == nil {
		return policy.Deny(pqc.ErrInvalidKey)
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if err := sk.checkAliveLocked(); err != nil {
		return policy.Deny(err)
	}
	return sk.supportLocked(op)
}

// +checklocksread:sk.mu
func (sk *privateKey) supportLocked(op pqc.Operation) pqc.OperationSupport {
	switch op {
	case pqc.OpExportRaw:
		if sk.std != nil {
			if !sk.stdExportable {
				return policy.Deny(pqc.ErrKeyNotExportable)
			}
			return policy.Allow(pqc.BackendStandard)
		}
		if m := sk.dec; m != nil && (m.native != nil || m.customBytes != nil) {
			return sk.kem.operationSupport(pqc.OpExportSeed)
		}
		return policy.Deny(pqc.ErrKeyNotExportable)
	case pqc.OpDecapsulate:
		if sk.dec == nil {
			return policy.Deny(pqc.ErrUnsupportedSuite)
		}
		return sk.kem.operationSupport(op)
	default:
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
}
