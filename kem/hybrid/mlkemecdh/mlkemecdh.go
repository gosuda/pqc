package mlkemecdh

import (
	"crypto"
	"crypto/ecdh"
	stdmlkem "crypto/mlkem"
	"crypto/mlkem/mlkemtest"
	"crypto/rand"
	"crypto/subtle"
	"sync"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/keccak"
	"gosuda.org/pqc/internal/kemdet"
	"gosuda.org/pqc/internal/secretmem"
	"gosuda.org/pqc/internal/subtleext"
)

const (
	// SeedSize is the 32-byte master private key seed length.
	SeedSize = 32
	// SharedKeySize is the 32-byte combined shared secret length.
	SharedKeySize = 32

	MLKEM768P256PublicKeySize   = stdmlkem.EncapsulationKeySize768 + 65
	MLKEM768P256CiphertextSize  = stdmlkem.CiphertextSize768 + 65
	MLKEM1024P384PublicKeySize  = stdmlkem.EncapsulationKeySize1024 + 97
	MLKEM1024P384CiphertextSize = stdmlkem.CiphertextSize1024 + 97
)

type paramID uint8

const (
	paramInvalid paramID = iota
	param768P256
	param1024P384
)

// Parameters identifies a draft-ietf-hpke-pq ML-KEM + NIST ECDH hybrid KEM parameter set.
type Parameters struct {
	id paramID
}

// MLKEM768P256 returns the MLKEM768-P256 parameter set (HPKE KEM ID 0x0050).
func MLKEM768P256() Parameters { return Parameters{id: param768P256} }

// MLKEM1024P384 returns the MLKEM1024-P384 parameter set (HPKE KEM ID 0x0051).
func MLKEM1024P384() Parameters { return Parameters{id: param1024P384} }

type paramSpec struct {
	name        string
	label       string
	pqPKSize    int
	pqCTSize    int
	ecdhSize    int
	pkSize      int
	ctSize      int
	encSeedSize int
}

var paramTable = [3]paramSpec{
	param768P256: {
		name: "MLKEM768-P256", label: "MLKEM768-P256",
		pqPKSize: stdmlkem.EncapsulationKeySize768, pqCTSize: stdmlkem.CiphertextSize768,
		ecdhSize: 32,
		pkSize:   MLKEM768P256PublicKeySize, ctSize: MLKEM768P256CiphertextSize, encSeedSize: 64,
	},
	param1024P384: {
		name: "MLKEM1024-P384", label: "MLKEM1024-P384",
		pqPKSize: stdmlkem.EncapsulationKeySize1024, pqCTSize: stdmlkem.CiphertextSize1024,
		ecdhSize: 48,
		pkSize:   MLKEM1024P384PublicKeySize, ctSize: MLKEM1024P384CiphertextSize, encSeedSize: 80,
	},
}

func (p Parameters) spec() (paramSpec, error) {
	if p.id < param768P256 || p.id > param1024P384 {
		return paramSpec{}, pqc.ErrInvalidKey
	}
	return paramTable[p.id], nil
}

func (p Parameters) curve() ecdh.Curve {
	if p.id == param1024P384 {
		return ecdh.P384()
	}
	return ecdh.P256()
}

// String returns the canonical parameter set name.
func (p Parameters) String() string {
	s, err := p.spec()
	if err != nil {
		return "MLKEM-ECDH-invalid"
	}
	return s.name
}

// PublicKeySize returns the encoded public key length in bytes.
func (p Parameters) PublicKeySize() int { s, _ := p.spec(); return s.pkSize }

// PrivateKeySize returns the 32-byte master seed length.
func (p Parameters) PrivateKeySize() int {
	if _, err := p.spec(); err != nil {
		return 0
	}
	return SeedSize
}

// CiphertextSize returns the ciphertext length in bytes.
func (p Parameters) CiphertextSize() int { s, _ := p.spec(); return s.ctSize }

// SharedKeySize returns the 32-byte shared secret length.
func (p Parameters) SharedKeySize() int {
	if _, err := p.spec(); err != nil {
		return 0
	}
	return SharedKeySize
}

// EncapsulationSeedSize returns the deterministic encapsulation seed length (32B ML-KEM || curveSeedSize).
func (p Parameters) EncapsulationSeedSize() int { s, _ := p.spec(); return s.encSeedSize }

func (s paramSpec) combineSharedSecret(ssPQ, ssT, ctT, pkT []byte) [SharedKeySize]byte {
	k := keccak.NewSHA3256()
	k.Write(ssPQ)
	k.Write(ssT)
	k.Write(ctT)
	k.Write(pkT)
	k.Write([]byte(s.label))
	var out [SharedKeySize]byte
	k.Read(out[:])
	k.Zeroize()
	return out
}

// PublicKey is an immutable ML-KEM + NIST ECDH hybrid public key implementing crypto.Encapsulator.
type PublicKey struct {
	params Parameters
	pq     crypto.Encapsulator
	t      *ecdh.PublicKey
	raw    [MLKEM1024P384PublicKeySize]byte
	rawLen int
}

// NewPublicKey parses and validates an MLKEM768-P256 or MLKEM1024-P384 public key.
func NewPublicKey(params Parameters, b []byte) (*PublicKey, error) {
	spec, err := params.spec()
	if err != nil {
		return nil, err
	}
	pkSize, pqPKSize := spec.pkSize, spec.pqPKSize
	if len(b) != pkSize || pqPKSize < 0 || pqPKSize > len(b) || pkSize > MLKEM1024P384PublicKeySize {
		return nil, pqc.ErrInvalidKey
	}
	pq, err := parsePQPublicKey(params.id, b[:pqPKSize])
	if err != nil {
		return nil, pqc.ErrInvalidKey
	}
	tPub, err := params.curve().NewPublicKey(b[pqPKSize:])
	if err != nil {
		return nil, pqc.ErrInvalidKey
	}
	pk := &PublicKey{params: params, pq: pq, t: tPub, rawLen: pkSize}
	copy(pk.raw[:], b)
	return pk, nil
}

func parsePQPublicKey(id paramID, b []byte) (crypto.Encapsulator, error) {
	if id == param1024P384 {
		return stdmlkem.NewEncapsulationKey1024(b)
	}
	return stdmlkem.NewEncapsulationKey768(b)
}

// Parameters returns the hybrid parameter set of pk.
func (pk *PublicKey) Parameters() Parameters {
	if pk == nil {
		return Parameters{}
	}
	return pk.params
}

func (pk *PublicKey) rawBytes() []byte {
	if pk == nil {
		return nil
	}
	n := pk.rawLen
	if n <= 0 || n > len(pk.raw) {
		return nil
	}
	return pk.raw[:n]
}

// Bytes returns a fresh copy of the encoded public key.
func (pk *PublicKey) Bytes() []byte {
	raw := pk.rawBytes()
	if raw == nil {
		return nil
	}
	out := make([]byte, len(raw))
	copy(out, raw)
	return out
}

// Equal reports whether pk and x represent the same public key.
func (pk *PublicKey) Equal(x crypto.PublicKey) bool {
	other, ok := x.(*PublicKey)
	if !ok || pk == nil || other == nil || pk.params != other.params {
		return false
	}
	a, b := pk.rawBytes(), other.rawBytes()
	if a == nil || b == nil {
		return false
	}
	return subtle.ConstantTimeCompare(a, b) == 1
}

func (pk *PublicKey) mustInit() paramSpec {
	if pk == nil || pk.rawLen == 0 {
		panic("pqc: uninitialized public key")
	}
	spec, err := pk.params.spec()
	if err != nil {
		panic("pqc: uninitialized public key")
	}
	return spec
}

// Encapsulate generates a combined shared secret and ciphertext, implementing crypto.Encapsulator.
func (pk *PublicKey) Encapsulate() (sharedKey, ciphertext []byte) {
	spec := pk.mustInit()
	sharedKey = make([]byte, SharedKeySize)
	ciphertext = make([]byte, spec.ctSize)
	if err := pk.EncapsulateTo(sharedKey, ciphertext); err != nil {
		panic("pqc: mlkemecdh encapsulation failed: " + err.Error())
	}
	return sharedKey, ciphertext
}

func (pk *PublicKey) rawTail(pqPKSize, pkSize int) ([]byte, bool) {
	if pqPKSize < 0 || pqPKSize > pkSize || pkSize > len(pk.raw) {
		return nil, false
	}
	return pk.raw[pqPKSize:pkSize], true
}

func (s paramSpec) validCTBounds() bool {
	return s.pqCTSize >= 0 && s.pqCTSize <= s.ctSize && s.ctSize <= MLKEM1024P384CiphertextSize
}

func writeHybridCT(dst, ctPQ, ctT []byte, spec paramSpec) {
	pqCTSize, ctSize := spec.pqCTSize, spec.ctSize
	if pqCTSize < 0 || pqCTSize > ctSize || ctSize > len(dst) {
		return
	}
	copy(dst[:pqCTSize], ctPQ)
	copy(dst[pqCTSize:ctSize], ctT)
}

// EncapsulateTo writes the shared secret and ciphertext into caller-supplied exact-length buffers.
func (pk *PublicKey) EncapsulateTo(sharedKey, ciphertext []byte) error {
	spec := pk.mustInit()
	if len(sharedKey) != SharedKeySize || len(ciphertext) != spec.ctSize {
		return pqc.ErrShortBuffer
	}
	pkT, ok := pk.rawTail(spec.pqPKSize, spec.pkSize)
	if !ok || !spec.validCTBounds() {
		return pqc.ErrInvalidKey
	}
	ephT, err := pk.t.Curve().GenerateKey(rand.Reader)
	if err != nil {
		return pqc.ErrInvalidKey
	}
	ssT, err := ephT.ECDH(pk.t)
	if err != nil {
		return pqc.ErrInvalidKey
	}
	ctT := ephT.PublicKey().Bytes()
	ssPQ, ctPQ := pk.pq.Encapsulate()

	var ss [SharedKeySize]byte
	var ctBuf [MLKEM1024P384CiphertextSize]byte
	secretmem.Do(func() {
		ss = spec.combineSharedSecret(ssPQ, ssT, ctT, pkT)
		subtleext.ClearBytes(ssPQ)
		subtleext.ClearBytes(ssT)
	})
	writeHybridCT(ctBuf[:], ctPQ, ctT, spec)
	copy(sharedKey, ss[:])
	copy(ciphertext, ctBuf[:])
	subtleext.Clear32(&ss)
	return nil
}

// EncapsulateWithSeed implements internal/kemdet.Encapsulator for deterministic KATs via kem/kemtest.
func (pk *PublicKey) EncapsulateWithSeed(_ kemdet.Token, seed []byte) (sharedKey, ciphertext []byte, err error) {
	if pk == nil || pk.rawLen == 0 {
		return nil, nil, pqc.ErrInvalidKey
	}
	spec, err := pk.params.spec()
	if err != nil {
		return nil, nil, err
	}
	if len(seed) != spec.encSeedSize || len(seed) < 32 {
		return nil, nil, pqc.ErrInvalidInput
	}
	pkT, ok := pk.rawTail(spec.pqPKSize, spec.pkSize)
	if !ok || !spec.validCTBounds() {
		return nil, nil, pqc.ErrInvalidKey
	}
	return pk.encapsulateSeedValidated(spec, pkT, seed)
}

func (pk *PublicKey) encapsulateSeedValidated(spec paramSpec, pkT, seed []byte) (sharedKey, ciphertext []byte, err error) {
	if len(seed) < 32 {
		return nil, nil, pqc.ErrInvalidInput
	}
	ssPQ, ctPQ, err := encapsPQDeterministic(pk.pq, seed[:32])
	if err != nil {
		return nil, nil, err
	}
	ephT := deriveECDHKeyFromSeed(pk.t.Curve(), seed[32:])
	ssT, err := ephT.ECDH(pk.t)
	if err != nil {
		return nil, nil, pqc.ErrInvalidKey
	}
	ctT := ephT.PublicKey().Bytes()
	ss := spec.combineSharedSecret(ssPQ, ssT, ctT, pkT)
	subtleext.ClearBytes(ssPQ)
	subtleext.ClearBytes(ssT)

	ct := make([]byte, spec.ctSize)
	writeHybridCT(ct, ctPQ, ctT, spec)
	out := append([]byte(nil), ss[:]...)
	subtleext.Clear32(&ss)
	return out, ct, nil
}

func encapsPQDeterministic(pq crypto.Encapsulator, seed []byte) ([]byte, []byte, error) {
	switch k := pq.(type) {
	case *stdmlkem.EncapsulationKey768:
		return mlkemtest.Encapsulate768(k, seed)
	case *stdmlkem.EncapsulationKey1024:
		return mlkemtest.Encapsulate1024(k, seed)
	default:
		return nil, nil, pqc.ErrInvalidKey
	}
}

func deriveECDHKeyFromSeed(curve ecdh.Curve, raw []byte) *ecdh.PrivateKey {
	if k, err := curve.NewPrivateKey(raw); err == nil {
		return k
	}
	// Deterministic rejection fallback if raw >= curve order N.
	xof := keccak.NewSHAKE256()
	xof.Write(raw)
	defer xof.Zeroize()
	var buf [48]byte
	defer subtleext.ClearBytes(buf[:])
	n := min(len(raw), len(buf))
	for {
		xof.Read(buf[:n])
		if k, err := curve.NewPrivateKey(buf[:n]); err == nil {
			return k
		}
	}
}

// PrivateKey is an ML-KEM + NIST ECDH hybrid decapsulation key implementing crypto.Decapsulator.
type PrivateKey struct {
	mu sync.RWMutex
	// +checklocks:mu
	destroyed bool
	params    Parameters
	// +checklocks:mu
	seed [SeedSize]byte
	// +checklocks:mu
	pq crypto.Decapsulator
	// +checklocks:mu
	t   *ecdh.PrivateKey
	pub *PublicKey
}

// GenerateKey generates a fresh random MLKEM768-P256 or MLKEM1024-P384 private key.
func GenerateKey(params Parameters) (*PrivateKey, error) {
	if _, err := params.spec(); err != nil {
		return nil, err
	}
	var seed [SeedSize]byte
	_, _ = rand.Read(seed[:])
	sk, err := NewPrivateKey(params, seed[:])
	subtleext.Clear32(&seed)
	return sk, err
}

// NewPrivateKey derives a hybrid private key from a 32-byte seed matching Go stdlib crypto/hpke.
func NewPrivateKey(params Parameters, seed []byte) (*PrivateKey, error) {
	spec, err := params.spec()
	if err != nil {
		return nil, err
	}
	if len(seed) != SeedSize {
		return nil, pqc.ErrInvalidKey
	}
	xof := keccak.NewSHAKE256()
	xof.Write(seed)
	defer xof.Zeroize()

	var pqSeed [stdmlkem.SeedSize]byte
	xof.Read(pqSeed[:])
	defer subtleext.ClearBytes(pqSeed[:])

	pq, err := newPQPrivateKey(params.id, pqSeed[:])
	if err != nil {
		return nil, pqc.ErrInvalidKey
	}
	tPriv := sampleECDHPrivateKey(params.curve(), &xof, spec.ecdhSize)

	pqPKSize, pkSize := spec.pqPKSize, spec.pkSize
	if pqPKSize < 0 || pqPKSize > pkSize || pkSize > MLKEM1024P384PublicKeySize {
		return nil, pqc.ErrInvalidKey
	}
	var rawPK [MLKEM1024P384PublicKeySize]byte
	copy(rawPK[:pqPKSize], pq.Encapsulator().Bytes())
	copy(rawPK[pqPKSize:pkSize], tPriv.PublicKey().Bytes())
	pub := &PublicKey{params: params, pq: pq.Encapsulator(), t: tPriv.PublicKey(), raw: rawPK, rawLen: pkSize}

	var seedBuf [SeedSize]byte
	copy(seedBuf[:], seed)
	sk := &PrivateKey{params: params, seed: seedBuf, pq: pq, t: tPriv, pub: pub}
	subtleext.Clear32(&seedBuf)
	return sk, nil
}

func newPQPrivateKey(id paramID, seed []byte) (crypto.Decapsulator, error) {
	if id == param1024P384 {
		return stdmlkem.NewDecapsulationKey1024(seed)
	}
	return stdmlkem.NewDecapsulationKey768(seed)
}

func sampleECDHPrivateKey(curve ecdh.Curve, xof *keccak.Sponge, seedSize int) *ecdh.PrivateKey {
	var buf [48]byte
	defer subtleext.ClearBytes(buf[:])
	if seedSize <= 0 || seedSize > len(buf) {
		panic("pqc: invalid ecdh seed size")
	}
	for {
		xof.Read(buf[:seedSize])
		if k, err := curve.NewPrivateKey(buf[:seedSize]); err == nil {
			return k
		}
	}
}

// Parameters returns the hybrid parameter set of sk.
func (sk *PrivateKey) Parameters() Parameters {
	if sk == nil {
		return Parameters{}
	}
	return sk.params
}

// PublicKey returns the immutable public key corresponding to sk.
func (sk *PrivateKey) PublicKey() *PublicKey {
	if sk == nil {
		return nil
	}
	return sk.pub
}

// Encapsulator implements crypto.Decapsulator.
func (sk *PrivateKey) Encapsulator() crypto.Encapsulator {
	pk := sk.PublicKey()
	if pk == nil {
		return nil
	}
	return pk
}

// +checklocksread:sk.mu
func (sk *PrivateKey) isInitLocked() bool {
	return sk.pq != nil && sk.t != nil && sk.pub != nil
}

// Bytes returns a fresh copy of the 32-byte master seed, or nil if uninitialized or destroyed.
func (sk *PrivateKey) Bytes() []byte {
	if sk == nil {
		return nil
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed || !sk.isInitLocked() {
		return nil
	}
	out := make([]byte, SeedSize)
	copy(out, sk.seed[:])
	return out
}

// Decapsulate derives the combined 32-byte shared secret from ciphertext.
// Returns ErrInvalidCiphertext on ciphertext length mismatch or invalid ECDH ciphertext point.
func (sk *PrivateKey) Decapsulate(ciphertext []byte) ([]byte, error) {
	var ss [SharedKeySize]byte
	if err := sk.DecapsulateTo(ss[:], ciphertext); err != nil {
		return nil, err
	}
	out := make([]byte, SharedKeySize)
	copy(out, ss[:])
	subtleext.Clear32(&ss)
	return out, nil
}

// DecapsulateTo writes the decapsulated 32-byte shared secret into sharedKey (aliasing-safe).
// Returns ErrInvalidCiphertext on ciphertext length mismatch or invalid ECDH ciphertext point.
func (sk *PrivateKey) DecapsulateTo(sharedKey, ciphertext []byte) error {
	if sk == nil {
		return pqc.ErrInvalidKey
	}
	spec, err := sk.params.spec()
	if err != nil {
		return err
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if err := sk.checkDecapPrecondLocked(spec, sharedKey, ciphertext); err != nil {
		return err
	}
	return sk.decapsLocked(spec, sharedKey, ciphertext)
}

// +checklocksread:sk.mu
func (sk *PrivateKey) checkDecapPrecondLocked(spec paramSpec, sharedKey, ciphertext []byte) error {
	if sk.destroyed {
		return pqc.ErrKeyDestroyed
	}
	if !sk.isInitLocked() {
		return pqc.ErrInvalidKey
	}
	if len(sharedKey) != SharedKeySize {
		return pqc.ErrShortBuffer
	}
	if len(ciphertext) != spec.ctSize {
		return pqc.ErrInvalidCiphertext
	}
	return nil
}

// +checklocksread:sk.mu
func (sk *PrivateKey) decapsLocked(spec paramSpec, sharedKey, ciphertext []byte) error {
	pqCTSize, pqPKSize, pkSize := spec.pqCTSize, spec.pqPKSize, spec.pkSize
	if pqCTSize < 0 || pqCTSize > len(ciphertext) ||
		pqPKSize < 0 || pqPKSize > pkSize || pkSize > len(sk.pub.raw) {
		return pqc.ErrInvalidCiphertext
	}
	ctPQ := ciphertext[:pqCTSize]
	ctT := ciphertext[pqCTSize:]
	ssPQ, err := sk.pq.Decapsulate(ctPQ)
	if err != nil {
		return pqc.ErrInvalidCiphertext
	}
	peerT, err := sk.t.Curve().NewPublicKey(ctT)
	if err != nil {
		subtleext.ClearBytes(ssPQ)
		return pqc.ErrInvalidCiphertext
	}
	ssT, err := sk.t.ECDH(peerT)
	if err != nil {
		subtleext.ClearBytes(ssPQ)
		return pqc.ErrInvalidCiphertext
	}
	var ss [SharedKeySize]byte
	pkT := sk.pub.raw[pqPKSize:pkSize]
	secretmem.Do(func() {
		ss = spec.combineSharedSecret(ssPQ, ssT, ctT, pkT)
		subtleext.ClearBytes(ssPQ)
		subtleext.ClearBytes(ssT)
	})
	copy(sharedKey, ss[:])
	subtleext.Clear32(&ss)
	return nil
}

// Destroy wipes private key material and marks sk unusable. Repeated calls are idempotent.
func (sk *PrivateKey) Destroy() {
	if sk == nil {
		return
	}
	sk.mu.Lock()
	defer sk.mu.Unlock()
	if sk.destroyed || !sk.isInitLocked() {
		return
	}
	subtleext.Clear32(&sk.seed)
	sk.pq = nil
	sk.t = nil
	sk.destroyed = true
}

// Equal compares two private keys in constant time without lock-order deadlocks.
func (sk *PrivateKey) Equal(x crypto.PrivateKey) bool {
	other, ok := x.(*PrivateKey)
	if !ok || sk == nil || other == nil || sk.params != other.params {
		return false
	}
	if sk == other {
		return sk.isAlive()
	}
	var a, b [SeedSize]byte
	okA := sk.copySeedSnapshot(&a)
	okB := other.copySeedSnapshot(&b)
	eq := okA && okB && subtleext.Equal32(&a, &b) == 1
	subtleext.Clear32(&a)
	subtleext.Clear32(&b)
	return eq
}

func (sk *PrivateKey) isAlive() bool {
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	return !sk.destroyed && sk.isInitLocked()
}

func (sk *PrivateKey) copySeedSnapshot(dst *[SeedSize]byte) bool {
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed || !sk.isInitLocked() {
		return false
	}
	*dst = sk.seed
	return true
}
