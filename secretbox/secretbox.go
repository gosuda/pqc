// Package secretbox provides misuse-resistant, key-committing (CMT-4) 256-bit symmetric
// authenticated encryption and OAE2 STREAM framing with key-method APIs.
package secretbox

import (
	"crypto/rand"
	"crypto/subtle"
	"encoding/binary"
	"math"
	"sync"
	"sync/atomic"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/boxaead"
	"gosuda.org/pqc/internal/policy"
	"gosuda.org/pqc/internal/secretmem"
	"gosuda.org/pqc/internal/slicealias"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/internal/wire"
)

const (
	// KeySize is the uniform 256-bit symmetric key length across all secretbox suites.
	KeySize = boxaead.SymKeySize
	// DefaultChunkSize is the default OAE2 STREAM chunk size (64 KiB).
	DefaultChunkSize = 64 * 1024
	// DeterministicSealOverhead is the fixed byte overhead for DeterministicKey (2B StartHeader + 48B CTX tag).
	DeterministicSealOverhead = wire.StartHeaderSize + boxaead.OrigTagSize + boxaead.CTXTagSize
)

// Suite identifies a vetted randomized 256-bit CMT-4 secretbox suite.
type Suite struct {
	id pqc.SuiteID
}

// Default returns the default randomized secretbox suite 0x11 (AEGIS-256-CMT).
func Default() Suite { return Suite{id: pqc.SuiteSecretBoxAEGIS256CMT} }

// NIST returns the NIST-oriented secretbox suite 0x12 (XAES-256-GCM-CTX).
func NIST() Suite { return Suite{id: pqc.SuiteSecretBoxXAES256GCMCTX} }

// Alternative returns the software-friendly secretbox suite 0x13 (XChaCha20-Poly1305-CTX).
func Alternative() Suite { return Suite{id: pqc.SuiteSecretBoxXChaCha20CTX} }

// SuiteByID looks up a randomized secretbox suite by SuiteID.
// Deterministic suite 0x1A is separated into DeterministicKey and returns ErrUnsupportedSuite.
func SuiteByID(id pqc.SuiteID) (Suite, error) {
	if id == pqc.SuiteSecretBoxAES256GCMSIVDetCTX {
		return Suite{}, pqc.ErrUnsupportedSuite
	}
	spec, ok := pqc.LookupSuiteSpec(id)
	if !ok || spec.Family != pqc.FamilySecretBox {
		return Suite{}, pqc.ErrUnsupportedSuite
	}
	return Suite{id: id}, nil
}

func (s Suite) spec() (pqc.SuiteSpec, error) {
	if s.id == pqc.SuiteSecretBoxAES256GCMSIVDetCTX {
		return pqc.SuiteSpec{}, pqc.ErrUnsupportedSuite
	}
	spec, ok := pqc.LookupSuiteSpec(s.id)
	if !ok || spec.Family != pqc.FamilySecretBox {
		return pqc.SuiteSpec{}, pqc.ErrUnsupportedSuite
	}
	return spec, nil
}

// ID returns the 16-bit SuiteID of s.
func (s Suite) ID() pqc.SuiteID { return s.id }

// Name returns the canonical suite name, or "secretbox-invalid" for zero/invalid suites.
func (s Suite) Name() string {
	spec, err := s.spec()
	if err != nil {
		return "secretbox-invalid"
	}
	return spec.Name
}

// Spec returns the immutable SuiteSpec metadata for s, or a zero SuiteSpec if invalid.
func (s Suite) Spec() pqc.SuiteSpec {
	spec, err := s.spec()
	if err != nil {
		return pqc.SuiteSpec{}
	}
	return spec
}

// Security returns the security metadata for s, or a zero value for invalid suites.
func (s Suite) Security() pqc.Security {
	spec, err := s.spec()
	if err != nil {
		return pqc.Security{}
	}
	return spec.Security
}

// SealOverhead returns the exact byte overhead added by Seal/AppendSeal, or 0 for invalid suites.
func (s Suite) SealOverhead() int {
	spec, err := s.spec()
	if err != nil {
		return 0
	}
	return wire.StartHeaderSize + spec.EncOrSaltSize + spec.TagSize
}

// Support reports current execution support for an operation on s.
func (s Suite) Support(op pqc.Operation) pqc.OperationSupport {
	spec, err := s.spec()
	if err != nil {
		return policy.Deny(err)
	}
	return suiteSupport(spec, op)
}

func suiteSupport(spec pqc.SuiteSpec, op pqc.Operation) pqc.OperationSupport {
	switch op {
	case pqc.OpGenerateKey:
		return policy.Allow(pqc.BackendStandard)
	case pqc.OpImportRaw, pqc.OpParseKey, pqc.OpExportRaw, pqc.OpExportBinary:
		return policy.Allow(pqc.BackendLocal)
	case pqc.OpNewWriter, pqc.OpNewReader:
		if !spec.SupportsMode(pqc.ModeStream) {
			return policy.Deny(pqc.ErrUnsupportedSuite)
		}
		return aeadSupport(spec.AEAD, pqc.BackendMixed)
	case pqc.OpSeal, pqc.OpOpen:
		if spec.AEAD == pqc.AEADAEGIS256CMT {
			return aeadSupport(spec.AEAD, pqc.BackendLocal)
		}
		return aeadSupport(spec.AEAD, pqc.BackendMixed)
	default:
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
}

func aeadSupport(aead pqc.AEADID, backend pqc.Backend) pqc.OperationSupport {
	if err := boxaead.CheckRuntimeSupport(aead); err != nil {
		return policy.Deny(err)
	}
	return policy.Allow(backend)
}

// GenerateKey generates a random 256-bit key bound to suite s.
func (s Suite) GenerateKey() (*Key, error) {
	if _, err := s.spec(); err != nil {
		return nil, err
	}
	var raw [KeySize]byte
	defer subtleext.Clear32(&raw)
	_, _ = rand.Read(raw[:])
	return newKey(s, raw[:]), nil
}

// ImportKey copies a 32-byte raw secret key and binds it to suite s.
func (s Suite) ImportKey(raw []byte) (*Key, error) {
	if _, err := s.spec(); err != nil {
		return nil, err
	}
	return s.importKey(raw)
}

func (s Suite) importKey(raw []byte) (*Key, error) {
	if len(raw) != KeySize {
		return nil, pqc.ErrInvalidKey
	}
	return newKey(s, raw), nil
}

func newKey(s Suite, raw []byte) *Key {
	k := &Key{suite: s}
	loadWords(&k.words, raw)
	return k
}

// ParseKey parses a v3 KeyHeader-tagged symmetric key bound to suite s.
func (s Suite) ParseKey(encoded []byte) (*Key, error) {
	if _, err := s.spec(); err != nil {
		return nil, err
	}
	raw, err := wire.DecodeKeyHeader(encoded, pqc.KeyKindSymKey, s.id)
	if err != nil {
		return nil, err
	}
	return s.importKey(raw)
}

// ParseKey parses a v3 KeyHeader-tagged key for the default suite.
func ParseKey(encoded []byte) (*Key, error) {
	return Default().ParseKey(encoded)
}

// GenerateKey generates a random 256-bit key bound to the Default() suite (0x11 AEGIS-256-CMT).
func GenerateKey() (*Key, error) {
	return Default().GenerateKey()
}

// Key is a 256-bit symmetric key bound to a single randomized secretbox Suite.
// It must not be copied after first use.
type Key struct {
	suite Suite
	life  keyLifetime
	words [4]atomic.Uint64
}

type keyLifetime struct {
	mu        sync.Mutex
	destroyed atomic.Bool
}

func (s *keyLifetime) destroy(words *[4]atomic.Uint64) {
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.destroyed.CompareAndSwap(false, true) {
		subtleext.ClearAtomicU64(words[:])
	}
}

func loadWords(words *[4]atomic.Uint64, raw []byte) {
	for i := range words {
		words[i].Store(binary.BigEndian.Uint64(raw[i*8:]))
	}
}

func (s *keyLifetime) snapshot(dst *[KeySize]byte, words *[4]atomic.Uint64) error {
	if s.destroyed.Load() {
		return pqc.ErrKeyDestroyed
	}
	for i := range words {
		binary.BigEndian.PutUint64(dst[i*8:], words[i].Load())
	}
	if s.destroyed.Load() {
		subtleext.Clear32(dst)
		return pqc.ErrKeyDestroyed
	}
	return nil
}

func encodeKey(id pqc.SuiteID, raw *[KeySize]byte) []byte {
	hdr := wire.EncodeKeyHeader(wire.KeyHeader{
		Version: pqc.WireVersion,
		KeyKind: pqc.KeyKindSymKey,
		SuiteID: id,
	})
	out := make([]byte, wire.KeyHeaderSize+KeySize)
	copy(out, hdr[:])
	copy(out[wire.KeyHeaderSize:], raw[:])
	return out
}

// Suite returns the Suite bound to k.
func (k *Key) Suite() Suite {
	if k == nil {
		return Suite{}
	}
	return k.suite
}

// SuiteID returns the SuiteID bound to k.
func (k *Key) SuiteID() pqc.SuiteID {
	if k == nil {
		return 0
	}
	return k.suite.id
}

// Security returns the security metadata for k's suite, or a zero value if k is nil or invalid.
func (k *Key) Security() pqc.Security {
	if k == nil {
		return pqc.Security{}
	}
	return k.suite.Security()
}

// Overhead returns the number of bytes added by Seal, or zero for an invalid key.
func (k *Key) Overhead() int {
	return k.Suite().SealOverhead()
}

// Support reports execution support for an operation on this key.
func (k *Key) Support(op pqc.Operation) pqc.OperationSupport {
	if k == nil || k.suite.id == 0 {
		return policy.Deny(pqc.ErrInvalidKey)
	}
	if k.life.destroyed.Load() {
		return policy.Deny(pqc.ErrKeyDestroyed)
	}
	switch op {
	case pqc.OpExportRaw, pqc.OpExportBinary, pqc.OpSeal, pqc.OpOpen, pqc.OpNewWriter, pqc.OpNewReader:
		return k.suite.Support(op)
	default:
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
}

// ExportRaw returns a fresh 32-byte copy of k.
func (k *Key) ExportRaw() ([]byte, error) {
	var raw [KeySize]byte
	return k.exportRaw(&raw)
}

// Keep ExportRaw small enough to inline so immediate consumers can keep raw on the stack.
//
//go:noinline
func (k *Key) exportRaw(raw *[KeySize]byte) ([]byte, error) {
	if _, err := k.snapshot(raw); err != nil {
		return nil, err
	}
	return raw[:], nil
}

// ExportBinary encodes k in v3 KeyHeader-tagged binary format (34 bytes).
func (k *Key) ExportBinary() ([]byte, error) {
	var raw [KeySize]byte
	defer subtleext.Clear32(&raw)
	if _, err := k.snapshot(&raw); err != nil {
		return nil, err
	}
	return encodeKey(k.SuiteID(), &raw), nil
}

// Destroy wipes the key material before returning. Repeated calls are idempotent.
func (k *Key) Destroy() {
	if k != nil {
		k.life.destroy(&k.words)
	}
}

func (k *Key) snapshot(dst *[KeySize]byte) (pqc.SuiteSpec, error) {
	if k == nil {
		return pqc.SuiteSpec{}, pqc.ErrInvalidKey
	}
	spec, err := k.suite.spec()
	if err != nil {
		return pqc.SuiteSpec{}, pqc.ErrInvalidKey
	}
	return spec, k.life.snapshot(dst, &k.words)
}

// Equal reports whether other is a non-destroyed Key with the same suite and secret bytes.
func (k *Key) Equal(other *Key) bool {
	if k == nil || other == nil {
		return false
	}
	if k == other {
		if _, err := k.suite.spec(); err != nil {
			return false
		}
		return !k.life.destroyed.Load()
	}
	if k.suite.id != other.suite.id {
		return false
	}
	var a, b [KeySize]byte
	defer subtleext.Clear32(&a)
	defer subtleext.Clear32(&b)
	if _, err := k.snapshot(&a); err != nil {
		return false
	}
	if _, err := other.snapshot(&b); err != nil {
		return false
	}
	return subtle.ConstantTimeCompare(a[:], b[:]) == 1
}

func checkAppendAlias(dst []byte, needed int, in, aad []byte) error {
	if len(dst) > math.MaxInt-needed {
		return pqc.ErrMessageTooLarge
	}
	if outRegion, willReuse := slicealias.ProspectiveAppend(dst, needed); willReuse {
		if slicealias.AnyOverlap(outRegion, in) || slicealias.AnyOverlap(outRegion, aad) {
			return pqc.ErrInvalidInput
		}
	}
	return nil
}

func growAppendBuf(dst []byte, needed int) []byte {
	origLen := len(dst)
	if cap(dst)-origLen >= needed {
		return dst
	}
	grown := make([]byte, origLen, origLen+needed)
	copy(grown, dst)
	return grown
}

func wipeFailedAppend(dst []byte, origLen, ptLen int) {
	if cap(dst)-origLen >= ptLen {
		subtleext.ClearBytes(dst[origLen : origLen+ptLen])
	}
}

type ctxBoxParams struct {
	spec   pqc.SuiteSpec
	raw    *[KeySize]byte
	header []byte
	aad    []byte
}

func sealSecretBoxCTX(p ctxBoxParams, dst, plaintext []byte) ([]byte, error) {
	keyCopy := *p.raw
	defer subtleext.Clear32(&keyCopy)
	var nonceCopy [boxaead.SaltSize]byte
	nonceLen := copy(nonceCopy[:], p.header[wire.StartHeaderSize:])
	defer subtleext.Clear32(&nonceCopy)
	var aadStack [256]byte
	aadIn := boxaead.AppendSingleAAD(aadStack[:0], p.header, p.aad)
	return boxaead.SealSingle(boxaead.Op{
		AEADID: p.spec.AEAD, Key: &keyCopy, Nonce: nonceCopy[:nonceLen], AAD: aadIn,
	}, dst, plaintext)
}

func openSecretBoxCTX(p ctxBoxParams, dst, body []byte) ([]byte, error) {
	keyCopy := *p.raw
	defer subtleext.Clear32(&keyCopy)
	var nonceCopy [boxaead.SaltSize]byte
	nonceLen := copy(nonceCopy[:], p.header[wire.StartHeaderSize:])
	defer subtleext.Clear32(&nonceCopy)
	var aadStack [256]byte
	aadIn := boxaead.AppendSingleAAD(aadStack[:0], p.header, p.aad)
	return boxaead.OpenSingle(boxaead.Op{
		AEADID: p.spec.AEAD, Key: &keyCopy, Nonce: nonceCopy[:nonceLen], AAD: aadIn,
	}, dst, body)
}

// Seal encrypts and authenticates plaintext with a fresh random wire nonce.
func (k *Key) Seal(plaintext, aad []byte) ([]byte, error) {
	return k.AppendSeal(nil, plaintext, aad)
}

// AppendSeal encrypts plaintext and appends the complete v3 packet to dst.
// On AEGIS-256-CMT with sufficient dst capacity and len(aad) <= 214, AppendSeal performs zero heap allocations.
func (k *Key) AppendSeal(dst, plaintext, aad []byte) ([]byte, error) {
	var raw [KeySize]byte
	defer subtleext.Clear32(&raw)
	spec, err := k.snapshotForOperation(&raw)
	if err != nil {
		return nil, err
	}
	if spec.EncOrSaltSize <= 0 || spec.EncOrSaltSize > boxaead.SaltSize {
		return nil, pqc.ErrUnsupportedSuite
	}
	headerLen := wire.StartHeaderSize + spec.EncOrSaltSize
	overhead := headerLen + spec.TagSize
	if len(plaintext) > math.MaxInt-overhead {
		return nil, pqc.ErrMessageTooLarge
	}
	needed := overhead + len(plaintext)
	aadLen := uint64(len(aad)) + uint64(headerLen) + 8
	if err := boxaead.CheckAEADLimits(spec.AEAD, uint64(len(plaintext)), aadLen); err != nil {
		return nil, err
	}
	if err := checkAppendAlias(dst, needed, plaintext, aad); err != nil {
		return nil, err
	}

	origLen := len(dst)
	var headerBuf [wire.StartHeaderSize + boxaead.SaltSize]byte
	header := headerBuf[:headerLen]
	sh := wire.EncodeStartHeader(wire.StartHeader{
		Version: pqc.WireVersion,
		Mode:    pqc.ModeSingle,
		SuiteID: spec.ID,
	})
	copy(header[:wire.StartHeaderSize], sh[:])
	nonce := header[wire.StartHeaderSize:]
	_, _ = rand.Read(nonce)
	dst = append(growAppendBuf(dst, needed), header...)

	var sealed []byte
	var opErr error
	secretmem.Do(func() {
		sealed, opErr = sealSecretBoxBody(spec, &raw, header, nonce, aad, dst, plaintext)
	})
	if opErr != nil {
		wipeFailedAppend(dst, origLen, needed)
		return nil, opErr
	}
	return sealed, nil
}

func sealSecretBoxBody(spec pqc.SuiteSpec, raw *[KeySize]byte, header, nonce, aad, dst, plaintext []byte) ([]byte, error) {
	if spec.AEAD == pqc.AEADAEGIS256CMT {
		var aadStack [256]byte
		aadIn := boxaead.AppendSingleAAD(aadStack[:0], header, aad)
		var nonceArr [boxaead.SaltSize]byte
		copy(nonceArr[:], nonce)
		sealed, err := boxaead.SealAEGIS256CMT(boxaead.AEGIS256CMTOp{
			Key: raw, Nonce: &nonceArr, AAD: aadIn,
		}, dst, plaintext)
		subtleext.Clear32(&nonceArr)
		return sealed, err
	}
	return sealSecretBoxCTX(ctxBoxParams{spec: spec, raw: raw, header: header, aad: aad}, dst, plaintext)
}

func (k *Key) snapshotForOperation(raw *[KeySize]byte) (pqc.SuiteSpec, error) {
	spec, err := k.snapshot(raw)
	if err != nil {
		return pqc.SuiteSpec{}, err
	}
	return spec, boxaead.CheckRuntimeSupport(spec.AEAD)
}

// Open verifies and decrypts a single-shot secretbox packet produced by Seal or AppendSeal.
func (k *Key) Open(ciphertext, aad []byte) ([]byte, error) {
	return k.AppendOpen(nil, ciphertext, aad)
}

// AppendOpen verifies and decrypts ciphertext, appending plaintext to dst.
// On AEGIS-256-CMT with sufficient dst capacity and len(aad) <= 214, AppendOpen performs zero heap allocations.
func (k *Key) AppendOpen(dst, ciphertext, aad []byte) ([]byte, error) {
	var raw [KeySize]byte
	defer subtleext.Clear32(&raw)
	spec, err := k.snapshotForOperation(&raw)
	if err != nil {
		return nil, err
	}
	if _, _, err := wire.ValidateSingleHeader(ciphertext, spec.ID); err != nil {
		return nil, err
	}
	headerLen := wire.StartHeaderSize + spec.EncOrSaltSize
	if len(ciphertext) < headerLen+spec.TagSize {
		return nil, pqc.ErrOpenFailed
	}
	ptLen := len(ciphertext) - headerLen - spec.TagSize
	if err := checkAppendAlias(dst, ptLen, ciphertext, aad); err != nil {
		return nil, err
	}

	origLen := len(dst)
	header := ciphertext[:headerLen]
	nonce := header[wire.StartHeaderSize:]
	body := ciphertext[headerLen:]

	var out []byte
	var opErr error
	secretmem.Do(func() {
		out, opErr = openSecretBoxBody(spec, &raw, header, nonce, aad, dst, body)
	})
	if opErr != nil {
		wipeFailedAppend(dst, origLen, ptLen)
		return nil, opErr
	}
	return out, nil
}

func openSecretBoxBody(spec pqc.SuiteSpec, raw *[KeySize]byte, header, nonce, aad, dst, body []byte) ([]byte, error) {
	if spec.AEAD == pqc.AEADAEGIS256CMT {
		var aadStack [256]byte
		aadIn := boxaead.AppendSingleAAD(aadStack[:0], header, aad)
		var nonceArr [boxaead.SaltSize]byte
		copy(nonceArr[:], nonce)
		out, err := boxaead.OpenAEGIS256CMT(boxaead.AEGIS256CMTOp{
			Key: raw, Nonce: &nonceArr, AAD: aadIn,
		}, dst, body)
		subtleext.Clear32(&nonceArr)
		return out, err
	}
	return openSecretBoxCTX(ctxBoxParams{spec: spec, raw: raw, header: header, aad: aad}, dst, body)
}

// DeterministicKey is a dedicated 256-bit key for deterministic AES-256-GCM-SIV-CTX (suite 0x1A).
// Equal plaintexts under the same key and AAD produce identical ciphertexts; use only for
// key-wrap or deterministic deduplication where equality leakage is explicitly acceptable.
// It must not be copied after first use.
type DeterministicKey struct {
	initialized bool
	life        keyLifetime
	words       [4]atomic.Uint64
}

// GenerateDeterministicKey generates a fresh random 256-bit DeterministicKey for suite 0x1A.
func GenerateDeterministicKey() (*DeterministicKey, error) {
	var raw [KeySize]byte
	defer subtleext.Clear32(&raw)
	_, _ = rand.Read(raw[:])
	return newDeterministicKey(raw[:]), nil
}

// ImportDeterministicKey copies a 32-byte raw secret into a DeterministicKey for suite 0x1A.
func ImportDeterministicKey(raw []byte) (*DeterministicKey, error) {
	if len(raw) != KeySize {
		return nil, pqc.ErrInvalidKey
	}
	return newDeterministicKey(raw), nil
}

func newDeterministicKey(raw []byte) *DeterministicKey {
	k := &DeterministicKey{initialized: true}
	loadWords(&k.words, raw)
	return k
}

// ParseDeterministicKey parses a v3 KeyHeader-tagged DeterministicKey (suite 0x1A).
func ParseDeterministicKey(encoded []byte) (*DeterministicKey, error) {
	raw, err := wire.DecodeKeyHeader(encoded, pqc.KeyKindSymKey, pqc.SuiteSecretBoxAES256GCMSIVDetCTX)
	if err != nil {
		return nil, err
	}
	return ImportDeterministicKey(raw)
}

// SuiteID returns pqc.SuiteSecretBoxAES256GCMSIVDetCTX (0x1A), or 0 if k is nil.
func (k *DeterministicKey) SuiteID() pqc.SuiteID {
	if k == nil {
		return 0
	}
	return pqc.SuiteSecretBoxAES256GCMSIVDetCTX
}

// Security returns the security metadata for deterministic suite 0x1A, or a zero value if k is nil.
func (k *DeterministicKey) Security() pqc.Security {
	if k == nil {
		return pqc.Security{}
	}
	spec, _ := pqc.LookupSuiteSpec(pqc.SuiteSecretBoxAES256GCMSIVDetCTX)
	return spec.Security
}

// Overhead returns DeterministicSealOverhead (50 bytes), or 0 for an invalid key.
func (k *DeterministicKey) Overhead() int {
	if k == nil || !k.initialized {
		return 0
	}
	return DeterministicSealOverhead
}

// Support reports execution support for an operation on this key.
func (k *DeterministicKey) Support(op pqc.Operation) pqc.OperationSupport {
	if k == nil || !k.initialized {
		return policy.Deny(pqc.ErrInvalidKey)
	}
	if k.life.destroyed.Load() {
		return policy.Deny(pqc.ErrKeyDestroyed)
	}
	switch op {
	case pqc.OpExportRaw, pqc.OpExportBinary, pqc.OpSeal, pqc.OpOpen:
		spec, _ := pqc.LookupSuiteSpec(k.SuiteID())
		return suiteSupport(spec, op)
	default:
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
}

func (k *DeterministicKey) snapshot(dst *[KeySize]byte) error {
	if k == nil || !k.initialized {
		return pqc.ErrInvalidKey
	}
	return k.life.snapshot(dst, &k.words)
}

// ExportRaw returns a fresh 32-byte copy of k.
func (k *DeterministicKey) ExportRaw() ([]byte, error) {
	var raw [KeySize]byte
	return k.exportRaw(&raw)
}

// Keep ExportRaw small enough to inline so immediate consumers can keep raw on the stack.
//
//go:noinline
func (k *DeterministicKey) exportRaw(raw *[KeySize]byte) ([]byte, error) {
	if err := k.snapshot(raw); err != nil {
		return nil, err
	}
	return raw[:], nil
}

// ExportBinary encodes k in v3 KeyHeader-tagged binary format (34 bytes).
func (k *DeterministicKey) ExportBinary() ([]byte, error) {
	var raw [KeySize]byte
	defer subtleext.Clear32(&raw)
	if err := k.snapshot(&raw); err != nil {
		return nil, err
	}
	return encodeKey(k.SuiteID(), &raw), nil
}

// Destroy wipes the key material before returning. Repeated calls are idempotent.
func (k *DeterministicKey) Destroy() {
	if k != nil {
		k.life.destroy(&k.words)
	}
}

// Equal reports whether other is a non-destroyed DeterministicKey with identical secret bytes.
func (k *DeterministicKey) Equal(other *DeterministicKey) bool {
	if k == nil || other == nil {
		return false
	}
	if k == other {
		return k.initialized && !k.life.destroyed.Load()
	}
	var a, b [KeySize]byte
	defer subtleext.Clear32(&a)
	defer subtleext.Clear32(&b)
	if err := k.snapshot(&a); err != nil {
		return false
	}
	if err := other.snapshot(&b); err != nil {
		return false
	}
	return subtle.ConstantTimeCompare(a[:], b[:]) == 1
}

// Seal encrypts plaintext deterministically under suite 0x1A.
func (k *DeterministicKey) Seal(plaintext, aad []byte) ([]byte, error) {
	return k.AppendSeal(nil, plaintext, aad)
}

// AppendSeal encrypts plaintext deterministically under suite 0x1A and appends the packet to dst.
func (k *DeterministicKey) AppendSeal(dst, plaintext, aad []byte) ([]byte, error) {
	var raw [KeySize]byte
	defer subtleext.Clear32(&raw)
	if err := k.snapshot(&raw); err != nil {
		return nil, err
	}
	if len(plaintext) > math.MaxInt-DeterministicSealOverhead {
		return nil, pqc.ErrMessageTooLarge
	}
	needed := DeterministicSealOverhead + len(plaintext)
	aadLen := uint64(len(aad)) + wire.StartHeaderSize + 8
	if err := boxaead.CheckAEADLimits(pqc.AEADAES256GCMSIVDetCTX, uint64(len(plaintext)), aadLen); err != nil {
		return nil, err
	}
	if err := checkAppendAlias(dst, needed, plaintext, aad); err != nil {
		return nil, err
	}

	origLen := len(dst)
	sh := wire.EncodeStartHeader(wire.StartHeader{
		Version: pqc.WireVersion,
		Mode:    pqc.ModeSingle,
		SuiteID: pqc.SuiteSecretBoxAES256GCMSIVDetCTX,
	})
	var aadStack [256]byte
	aadIn := boxaead.AppendSingleAAD(aadStack[:0], sh[:], aad)
	dst = append(growAppendBuf(dst, needed), sh[:]...)

	var zeroNonce [12]byte
	var sealed []byte
	var err error
	secretmem.Do(func() {
		sealed, err = boxaead.SealSingle(boxaead.Op{
			AEADID: pqc.AEADAES256GCMSIVDetCTX, Key: &raw, Nonce: zeroNonce[:], AAD: aadIn,
		}, dst, plaintext)
	})
	if err != nil {
		wipeFailedAppend(dst, origLen, needed)
		return nil, err
	}
	return sealed, nil
}

// Open verifies and decrypts a deterministic suite 0x1A packet.
func (k *DeterministicKey) Open(ciphertext, aad []byte) ([]byte, error) {
	return k.AppendOpen(nil, ciphertext, aad)
}

// AppendOpen verifies and decrypts a deterministic suite 0x1A packet, appending plaintext to dst.
func (k *DeterministicKey) AppendOpen(dst, ciphertext, aad []byte) ([]byte, error) {
	var raw [KeySize]byte
	defer subtleext.Clear32(&raw)
	if err := k.snapshot(&raw); err != nil {
		return nil, err
	}
	if _, _, err := wire.ValidateSingleHeader(ciphertext, pqc.SuiteSecretBoxAES256GCMSIVDetCTX); err != nil {
		return nil, err
	}
	if len(ciphertext) < DeterministicSealOverhead {
		return nil, pqc.ErrOpenFailed
	}
	ptLen := len(ciphertext) - DeterministicSealOverhead
	if err := checkAppendAlias(dst, ptLen, ciphertext, aad); err != nil {
		return nil, err
	}

	origLen := len(dst)
	var aadStack [256]byte
	aadIn := boxaead.AppendSingleAAD(aadStack[:0], ciphertext[:wire.StartHeaderSize], aad)
	body := ciphertext[wire.StartHeaderSize:]
	var zeroNonce [12]byte
	var out []byte
	var err error
	secretmem.Do(func() {
		out, err = boxaead.OpenSingle(boxaead.Op{
			AEADID: pqc.AEADAES256GCMSIVDetCTX, Key: &raw, Nonce: zeroNonce[:], AAD: aadIn,
		}, dst, body)
	})
	if err != nil {
		wipeFailedAppend(dst, origLen, ptLen)
		return nil, err
	}
	return out, nil
}
