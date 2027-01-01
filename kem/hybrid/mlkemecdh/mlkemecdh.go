package mlkemecdh

import (
	"crypto"
	"crypto/ecdh"
	"crypto/fips140"
	"crypto/rand"
	"crypto/sha3"
	"crypto/subtle"
	"sync"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/entropy"
	"gosuda.org/pqc/internal/keccak"
	"gosuda.org/pqc/internal/secretmem"
	"gosuda.org/pqc/internal/slicealias"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/kem/mlkem"
	"gosuda.org/pqc/rng"
)

// Sizes in bytes for draft-ietf-hpke-pq ML-KEM + NIST ECDH hybrid keys and ciphertexts.
const (
	// SeedSize is the 32-byte master private key seed length.
	SeedSize = 32
	// SharedKeySize is the 32-byte combined shared secret length.
	SharedKeySize = 32

	MLKEM768P256PublicKeySize   = mlkem.MLKEM768PublicKeySize + 65
	MLKEM768P256CiphertextSize  = mlkem.MLKEM768CiphertextSize + 65
	MLKEM1024P384PublicKeySize  = mlkem.MLKEM1024PublicKeySize + 97
	MLKEM1024P384CiphertextSize = mlkem.MLKEM1024CiphertextSize + 97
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
		name: "MLKEM768-P256", label: domainMLKEM768P256,
		pqPKSize: mlkem.MLKEM768PublicKeySize, pqCTSize: mlkem.MLKEM768CiphertextSize,
		ecdhSize: 32,
		pkSize:   MLKEM768P256PublicKeySize, ctSize: MLKEM768P256CiphertextSize, encSeedSize: 64,
	},
	param1024P384: {
		name: "MLKEM1024-P384", label: domainMLKEM1024P384,
		pqPKSize: mlkem.MLKEM1024PublicKeySize, pqCTSize: mlkem.MLKEM1024CiphertextSize,
		ecdhSize: 48,
		pkSize:   MLKEM1024P384PublicKeySize, ctSize: MLKEM1024P384CiphertextSize, encSeedSize: 80,
	},
}

func (p Parameters) spec() (paramSpec, error) {
	if !validHybridParamIDCore(uint8(p.id)) || p.id < param768P256 || p.id > param1024P384 {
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

// Security returns the security metadata for p, or a zero value for invalid parameters.
func (p Parameters) Security() pqc.Security {
	switch p.id {
	case param768P256:
		return pqc.Security{
			Category:      pqc.Category3,
			IND:           pqc.INDCCA2,
			Reject:        pqc.RejectMixed,
			ClassicalBits: 128,
			ConstantTime:  true,
			FIPS:          pqc.FIPSDelegated,
			Status:        pqc.StatusFinal,
			Assumptions:   pqc.AssumptionECC | pqc.AssumptionStructuredLattice,
			Attrs:         pqc.AttrHonBindKCT | pqc.AttrHonBindKPK | pqc.AttrMalBindKCT,
		}
	case param1024P384:
		return pqc.Security{
			Category:      pqc.Category5,
			IND:           pqc.INDCCA2,
			Reject:        pqc.RejectMixed,
			ClassicalBits: 192,
			ConstantTime:  true,
			FIPS:          pqc.FIPSDelegated,
			Status:        pqc.StatusFinal,
			Assumptions:   pqc.AssumptionECC | pqc.AssumptionStructuredLattice,
			Attrs:         pqc.AttrHonBindKCT | pqc.AttrHonBindKPK | pqc.AttrMalBindKCT,
		}
	default:
		return pqc.Security{}
	}
}

func (s paramSpec) combineSharedSecret(id paramID, args hybridCombinerArgs) ([SharedKeySize]byte, bool) {
	var inBuf [hybridCoreMaxCombinerLen]byte
	n, ok := buildHybridCombinerInputCore(&inBuf, uint8(id), args)
	if !ok || n < 0 || n > len(inBuf) {
		subtleext.ClearBytes(inBuf[:])
		return [SharedKeySize]byte{}, false
	}
	var out [SharedKeySize]byte
	if fips140.Enabled() {
		h := sha3.New256()
		_, _ = h.Write(inBuf[:n])
		h.Sum(out[:0])
		subtleext.ClearBytes(inBuf[:])
		return out, true
	}
	k := keccak.NewSHA3256()
	k.Write(inBuf[:n])
	k.Read(out[:])
	k.Zeroize()
	subtleext.ClearBytes(inBuf[:])
	return out, true
}

// PublicKey is an immutable ML-KEM + NIST ECDH hybrid public key.
type PublicKey struct {
	params Parameters
	pq     *mlkem.PublicKey
	t      *ecdh.PublicKey
	raw    [MLKEM1024P384PublicKeySize]byte
	rawLen int
}

// ImportPublicKey validates and copies a hybrid public key for params.
func (params Parameters) ImportPublicKey(b []byte) (*PublicKey, error) {
	if _, err := params.spec(); err != nil {
		return nil, err
	}
	pqPKSize, pkSize, ok := validateHybridPublicKeyLenCore(uint8(params.id), len(b))
	if !ok || pqPKSize < 0 || pqPKSize > len(b) || pkSize > MLKEM1024P384PublicKeySize {
		return nil, pqc.ErrInvalidKey
	}
	pq, err := params.pqParameters().ImportPublicKey(b[:pqPKSize])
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

func (p Parameters) pqParameters() mlkem.Parameters {
	if p.id == param1024P384 {
		return mlkem.MLKEM1024()
	}
	return mlkem.MLKEM768()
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

// ExportRaw returns a fresh copy of the encoded public key.
func (pk *PublicKey) ExportRaw() ([]byte, error) {
	raw := pk.rawBytes()
	if raw == nil {
		return nil, pqc.ErrInvalidKey
	}
	return append([]byte(nil), raw...), nil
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

// Encapsulate generates a combined shared secret and ciphertext.
func (pk *PublicKey) Encapsulate() (sharedKey, ciphertext []byte, err error) {
	target, err := pk.encapsulationTarget()
	if err != nil {
		return nil, nil, err
	}
	ss := make([]byte, SharedKeySize)
	ct := make([]byte, target.spec.ctSize)
	if err := target.encapsulateDefault(encapResult{ss, ct}); err != nil {
		return nil, nil, err
	}
	return ss, ct, nil
}

// EncapsulateWithRNG uses only provider for both encapsulation components.
// It cannot supply explicit randomness to the standard ML-KEM backend.
func (pk *PublicKey) EncapsulateWithRNG(provider rng.Provider) (sharedKey, ciphertext []byte, err error) {
	if err := entropy.Validate(provider); err != nil {
		return nil, nil, err
	}
	target, err := pk.encapsulationTarget()
	if err != nil {
		return nil, nil, err
	}
	if target.pq.Support(pqc.OpEncapsulate).Backend != pqc.BackendLocal {
		return nil, nil, pqc.ErrUnsupportedSuite
	}
	eph, err := target.generateEphemeral(provider)
	if err != nil {
		return nil, nil, err
	}
	ssPQ, ctPQ, err := target.pq.EncapsulateWithRNG(provider)
	if err != nil {
		return nil, nil, err
	}
	defer subtleext.ClearBytes(ssPQ)
	ss := make([]byte, SharedKeySize)
	ct := make([]byte, target.spec.ctSize)
	if err := target.finishEncapsulation(encapResult{ss, ct}, encapResult{ssPQ, ctPQ}, eph); err != nil {
		return nil, nil, err
	}
	return ss, ct, nil
}

func (target encapTarget) generateEphemeral(provider rng.Provider) (*ecdh.PrivateKey, error) {
	curve := target.t.Curve()
	if curve == nil {
		return nil, pqc.ErrInvalidKey
	}
	var candidate [48]byte
	defer subtleext.ClearBytes(candidate[:])
	raw := candidate[:32]
	if target.id == param1024P384 {
		raw = candidate[:]
	}
	for {
		if err := entropy.Fill(provider, raw); err != nil {
			return nil, err
		}
		if eph, err := curve.NewPrivateKey(raw); err == nil {
			return eph, nil
		}
	}
}

func (pk *PublicKey) rawTail(pqPKSize, pkSize int) ([]byte, bool) {
	if pqPKSize < 0 || pqPKSize > pkSize || pkSize > len(pk.raw) {
		return nil, false
	}
	return pk.raw[pqPKSize:pkSize], true
}

type encapTarget struct {
	spec paramSpec
	id   paramID
	pq   *mlkem.PublicKey
	t    *ecdh.PublicKey
	raw  []byte
}

func (pk *PublicKey) encapsulationTarget() (encapTarget, error) {
	if pk == nil || pk.rawLen == 0 {
		return encapTarget{}, pqc.ErrInvalidKey
	}
	spec, err := pk.params.spec()
	if err != nil {
		return encapTarget{}, err
	}
	raw, ok := pk.rawTail(spec.pqPKSize, spec.pkSize)
	if !ok {
		return encapTarget{}, pqc.ErrInvalidKey
	}
	return encapTarget{spec: spec, id: pk.params.id, pq: pk.pq, t: pk.t, raw: raw}, nil
}

func validateEncapBuffers(id paramID, sharedKey, ciphertext []byte) error {
	if _, _, ok := validateHybridEncapOutLensCore(uint8(id), len(sharedKey), len(ciphertext)); !ok {
		return pqc.ErrShortBuffer
	}
	if slicealias.AnyOverlap(sharedKey, ciphertext) {
		return pqc.ErrInvalidInput
	}
	return nil
}

func (target encapTarget) encapPQ(ssPQ *[mlkem.SharedKeySize]byte, ctPQBuf *[mlkem.MLKEM1024CiphertextSize]byte) ([]byte, error) {
	pqCTSize := target.spec.pqCTSize
	if pqCTSize <= 0 || pqCTSize > mlkem.MLKEM1024CiphertextSize {
		return nil, pqc.ErrInvalidKey
	}
	ctPQ := ctPQBuf[:pqCTSize]
	if err := target.pq.EncapsulateTo(ssPQ[:], ctPQ); err != nil {
		return nil, err
	}
	return ctPQ, nil
}

// EncapsulateTo writes the shared secret and ciphertext into caller-supplied exact-length buffers.
func (pk *PublicKey) EncapsulateTo(sharedKey, ciphertext []byte) error {
	target, err := pk.encapsulationTarget()
	if err != nil {
		return err
	}
	if err := validateEncapBuffers(target.id, sharedKey, ciphertext); err != nil {
		return err
	}
	return target.encapsulateDefault(encapResult{sharedKey, ciphertext})
}

func (target encapTarget) encapsulateDefault(out encapResult) error {
	curve := target.t.Curve()
	if curve == nil {
		return pqc.ErrInvalidKey
	}
	eph, err := curve.GenerateKey(rand.Reader)
	if err != nil {
		return pqc.ErrInvalidKey
	}
	var ssPQ [mlkem.SharedKeySize]byte
	defer subtleext.Clear32(&ssPQ)
	var ctPQBuf [mlkem.MLKEM1024CiphertextSize]byte
	ctPQ, err := target.encapPQ(&ssPQ, &ctPQBuf)
	if err != nil {
		return err
	}
	return target.finishEncapsulation(out, encapResult{ssPQ[:], ctPQ}, eph)
}

type encapResult struct{ ss, ct []byte }

func (target encapTarget) finishEncapsulation(out, pq encapResult, eph *ecdh.PrivateKey) error {
	ssT, err := eph.ECDH(target.t)
	if err != nil {
		return pqc.ErrInvalidKey
	}
	defer subtleext.ClearBytes(ssT)
	if !target.combineAndPack(out, pq, encapResult{ssT, eph.PublicKey().Bytes()}) {
		return pqc.ErrInvalidKey
	}
	return nil
}

func (target encapTarget) combineAndPack(out, pq, t encapResult) bool {
	var ss [SharedKeySize]byte
	defer subtleext.Clear32(&ss)
	var combineOK bool
	args := hybridCombinerArgs{SSPQ: pq.ss, SST: t.ss, CTT: t.ct, PKT: target.raw}
	secretmem.Do(func() {
		ss, combineOK = target.spec.combineSharedSecret(target.id, args)
	})
	if !combineOK {
		return false
	}
	var packed [MLKEM1024P384CiphertextSize]byte
	if _, ok := packHybridCiphertextCore(packed[:], uint8(target.id), pq.ct, t.ct); !ok {
		return false
	}
	// The destination has the exact ciphertext size, so copy only its prefix.
	copy(out.ct, packed[:])
	copy(out.ss, ss[:])
	return true
}

// PrivateKey is an ML-KEM + NIST ECDH hybrid decapsulation key.
type PrivateKey struct {
	mu sync.RWMutex
	// +checklocks:mu
	destroyed bool
	params    Parameters
	// +checklocks:mu
	seed [SeedSize]byte
	// +checklocks:mu
	pq *mlkem.PrivateKey
	// +checklocks:mu
	t   *ecdh.PrivateKey
	pub *PublicKey // zeroize:public
}

// GenerateKey generates a fresh random MLKEM768-P256 or MLKEM1024-P384 private key.
func GenerateKey(params Parameters) (*PrivateKey, error) {
	if _, err := params.spec(); err != nil {
		return nil, err
	}
	var seed [SeedSize]byte
	_, _ = rand.Read(seed[:])
	defer subtleext.Clear32(&seed)
	return params.ImportSeed(seed[:])
}

// GenerateKeyWithRNG generates a fresh hybrid private key using provider.
func GenerateKeyWithRNG(params Parameters, provider rng.Provider) (*PrivateKey, error) {
	if _, err := params.spec(); err != nil {
		return nil, err
	}
	var seed [SeedSize]byte
	defer subtleext.Clear32(&seed)
	if err := entropy.Fill(provider, seed[:]); err != nil {
		return nil, err
	}
	return params.ImportSeed(seed[:])
}

// ImportSeed derives a hybrid private key from a 32-byte master seed matching Go's crypto/hpke.
func (params Parameters) ImportSeed(seed []byte) (*PrivateKey, error) {
	spec, err := params.spec()
	if err != nil {
		return nil, err
	}
	if len(seed) != SeedSize {
		return nil, pqc.ErrInvalidKey
	}
	var pqSeed [mlkem.SeedSize]byte
	defer subtleext.ClearBytes(pqSeed[:])
	var tPriv *ecdh.PrivateKey
	if fips140.Enabled() {
		sx := sha3.NewSHAKE256()
		_, _ = sx.Write(seed)
		_, _ = sx.Read(pqSeed[:])
		tPriv, err = sampleECDHPrivateKeyReader(params.curve(), sx, spec.ecdhSize)
	} else {
		xof := keccak.NewSHAKE256()
		defer xof.Zeroize()
		secretmem.Do(func() {
			xof.Write(seed)
			xof.Read(pqSeed[:])
		})
		tPriv, err = sampleECDHPrivateKey(params.curve(), &xof, spec.ecdhSize)
	}
	if err != nil {
		return nil, err
	}
	pq, err := params.pqParameters().ImportSeed(pqSeed[:])
	if err != nil {
		return nil, pqc.ErrInvalidKey
	}

	pqRaw, err := pq.PublicKey().ExportRaw()
	if err != nil {
		pq.Destroy()
		return nil, err
	}
	var rawPK [MLKEM1024P384PublicKeySize]byte
	pkSize, ok := packHybridPublicKeyCore(&rawPK, uint8(params.id), pqRaw, tPriv.PublicKey().Bytes())
	if !ok {
		pq.Destroy()
		return nil, pqc.ErrInvalidKey
	}
	pub := &PublicKey{params: params, pq: pq.PublicKey(), t: tPriv.PublicKey(), raw: rawPK, rawLen: pkSize}

	var seedBuf [SeedSize]byte
	copy(seedBuf[:], seed)
	sk := &PrivateKey{params: params, seed: seedBuf, pq: pq, t: tPriv, pub: pub}
	subtleext.Clear32(&seedBuf)
	return sk, nil
}

func sampleECDHPrivateKeyReader(curve ecdh.Curve, xof *sha3.SHAKE, seedSize int) (*ecdh.PrivateKey, error) {
	var buf [48]byte
	defer subtleext.ClearBytes(buf[:])
	if seedSize <= 0 || seedSize > len(buf) {
		return nil, pqc.ErrInvalidInput
	}
	for {
		_, _ = xof.Read(buf[:seedSize])
		if k, err := curve.NewPrivateKey(buf[:seedSize]); err == nil {
			return k, nil
		}
	}
}

func sampleECDHPrivateKey(curve ecdh.Curve, xof *keccak.Sponge, seedSize int) (*ecdh.PrivateKey, error) {
	var buf [48]byte
	defer subtleext.ClearBytes(buf[:])
	if seedSize <= 0 || seedSize > len(buf) {
		return nil, pqc.ErrInvalidInput
	}
	candidate := buf[:seedSize]
	for {
		secretmem.Do(func() {
			xof.Read(candidate)
		})
		if k, err := curve.NewPrivateKey(candidate); err == nil {
			return k, nil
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

// +checklocksread:sk.mu
func (sk *PrivateKey) isInitLocked() bool {
	return sk.pq != nil && sk.t != nil && sk.pub != nil
}

// ExportSeed returns a fresh copy of the 32-byte master seed.
func (sk *PrivateKey) ExportSeed() ([]byte, error) {
	out := make([]byte, SeedSize)
	if err := sk.seedTo(out); err != nil {
		return nil, err
	}
	return out, nil
}

func (sk *PrivateKey) seedTo(dst []byte) error {
	if sk == nil {
		return pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed {
		return pqc.ErrKeyDestroyed
	}
	if !sk.isInitLocked() {
		return pqc.ErrInvalidKey
	}
	copy(dst, sk.seed[:])
	return nil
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
	if err := sk.checkDecapPrecondLocked(sharedKey, ciphertext); err != nil {
		return err
	}
	return sk.decapsLocked(spec, sharedKey, ciphertext)
}

// +checklocksread:sk.mu
func (sk *PrivateKey) checkDecapPrecondLocked(sharedKey, ciphertext []byte) error {
	if sk.destroyed {
		return pqc.ErrKeyDestroyed
	}
	if !sk.isInitLocked() {
		return pqc.ErrInvalidKey
	}
	ssOK, ctOK, _ := validateHybridDecapLensCore(uint8(sk.params.id), len(sharedKey), len(ciphertext))
	if !ssOK {
		return pqc.ErrShortBuffer
	}
	if !ctOK {
		return pqc.ErrInvalidCiphertext
	}
	return nil
}

func decapECDH(t *ecdh.PrivateKey, ctT []byte) ([]byte, error) {
	if t == nil {
		return nil, pqc.ErrInvalidKey
	}
	curve := t.Curve()
	if curve == nil {
		return nil, pqc.ErrInvalidKey
	}
	peerT, err := curve.NewPublicKey(ctT)
	if err != nil {
		return nil, pqc.ErrInvalidCiphertext
	}
	ssT, err := t.ECDH(peerT)
	if err != nil {
		return nil, pqc.ErrInvalidCiphertext
	}
	return ssT, nil
}

// +checklocksread:sk.mu
func (sk *PrivateKey) decapsLocked(spec paramSpec, sharedKey, ciphertext []byte) error {
	_, ctOK, pqCTSize := validateHybridDecapLensCore(uint8(sk.params.id), len(sharedKey), len(ciphertext))
	pkT, pkOK := sk.pub.rawTail(spec.pqPKSize, spec.pkSize)
	if !ctOK || !pkOK || pqCTSize < 0 || pqCTSize > len(ciphertext) {
		return pqc.ErrInvalidCiphertext
	}
	ctPQ := ciphertext[:pqCTSize]
	ctT := ciphertext[pqCTSize:]
	var ssPQ [mlkem.SharedKeySize]byte
	if err := sk.pq.DecapsulateTo(ssPQ[:], ctPQ); err != nil {
		subtleext.Clear32(&ssPQ)
		return pqc.ErrInvalidCiphertext
	}
	ssT, err := decapECDH(sk.t, ctT)
	if err != nil {
		subtleext.Clear32(&ssPQ)
		return err
	}
	var ss [SharedKeySize]byte
	var combineOK bool
	secretmem.Do(func() {
		ss, combineOK = spec.combineSharedSecret(sk.params.id, hybridCombinerArgs{SSPQ: ssPQ[:], SST: ssT, CTT: ctT, PKT: pkT})
		subtleext.Clear32(&ssPQ)
		subtleext.ClearBytes(ssT)
	})
	if !combineOK {
		subtleext.Clear32(&ss)
		return pqc.ErrInvalidCiphertext
	}
	copy(sharedKey, ss[:])
	subtleext.Clear32(&ss)
	return nil
}

// Destroy wipes private key material and marks sk unusable. Repeated calls are idempotent.
//
//go:noinline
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
	if sk.pq != nil {
		sk.pq.Destroy()
	}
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
