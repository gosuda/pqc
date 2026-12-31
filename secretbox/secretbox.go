// Package secretbox provides misuse-resistant, key-committing (CMT-4) 256-bit symmetric
// authenticated encryption and OAE2 STREAM framing with key-method APIs.
package secretbox

import (
	"crypto/rand"
	"crypto/subtle"
	"math"
	"sync"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/boxaead"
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

// GenerateKey generates a random 256-bit key bound to suite s.
func (s Suite) GenerateKey() (*Key, error) {
	if _, err := s.spec(); err != nil {
		return nil, err
	}
	k := &Key{suite: s}
	_, _ = rand.Read(k.raw[:])
	return k, nil
}

// NewKey wraps a 32-byte raw secret key bound to suite s.
func (s Suite) NewKey(raw []byte) (*Key, error) {
	if _, err := s.spec(); err != nil {
		return nil, err
	}
	if len(raw) != KeySize {
		return nil, pqc.ErrInvalidKey
	}
	k := &Key{suite: s}
	copy(k.raw[:], raw)
	return k, nil
}

// UnmarshalKey parses a v3 KeyHeader-tagged symmetric key bound to suite s.
func (s Suite) UnmarshalKey(encoded []byte) (*Key, error) {
	if _, err := s.spec(); err != nil {
		return nil, err
	}
	raw, err := wire.DecodeKeyHeader(encoded, pqc.KeyKindSymKey, s.id)
	if err != nil {
		return nil, err
	}
	return s.NewKey(raw)
}

// GenerateKey generates a random 256-bit key bound to the Default() suite (0x11 AEGIS-256-CMT).
func GenerateKey() (*Key, error) {
	return Default().GenerateKey()
}

// Key is a 256-bit symmetric key bound to a single randomized secretbox Suite
// with concurrent-safe Destroy.
type Key struct {
	mu sync.RWMutex
	// +checklocks:mu
	destroyed bool
	suite     Suite
	// +checklocks:mu
	raw [KeySize]byte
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

// Bytes returns a fresh 32-byte copy of k.
func (k *Key) Bytes() ([]byte, error) {
	var raw [KeySize]byte
	if _, err := k.snapshot(&raw); err != nil {
		return nil, err
	}
	out := make([]byte, KeySize)
	copy(out, raw[:])
	subtleext.Clear32(&raw)
	return out, nil
}

// BytesTo copies the 32-byte raw key into dst without heap allocation.
func (k *Key) BytesTo(dst []byte) error {
	if len(dst) != KeySize {
		return pqc.ErrShortBuffer
	}
	var raw [KeySize]byte
	if _, err := k.snapshot(&raw); err != nil {
		return err
	}
	copy(dst, raw[:])
	subtleext.Clear32(&raw)
	return nil
}

// MarshalBinary encodes k in v3 KeyHeader-tagged binary format (34 bytes).
func (k *Key) MarshalBinary() ([]byte, error) {
	return k.AppendBinary(nil)
}

// AppendBinary appends the v3 KeyHeader-tagged binary encoding of k to dst.
func (k *Key) AppendBinary(dst []byte) ([]byte, error) {
	var raw [KeySize]byte
	defer subtleext.Clear32(&raw)
	if _, err := k.snapshot(&raw); err != nil {
		return nil, err
	}
	hdr := wire.EncodeKeyHeader(wire.KeyHeader{
		Version: pqc.WireVersion,
		KeyKind: pqc.KeyKindSymKey,
		SuiteID: k.suite.id,
	})
	dst = append(dst, hdr[:]...)
	return append(dst, raw[:]...), nil
}

// Destroy wipes key material from k. Repeated calls are idempotent.
func (k *Key) Destroy() {
	if k == nil {
		return
	}
	k.mu.Lock()
	defer k.mu.Unlock()
	if k.destroyed {
		return
	}
	subtleext.Clear32(&k.raw)
	k.destroyed = true
}

func (k *Key) snapshot(dst *[KeySize]byte) (pqc.SuiteSpec, error) {
	if k == nil {
		return pqc.SuiteSpec{}, pqc.ErrInvalidKey
	}
	spec, err := k.suite.spec()
	if err != nil {
		return pqc.SuiteSpec{}, pqc.ErrInvalidKey
	}
	k.mu.RLock()
	defer k.mu.RUnlock()
	if k.destroyed {
		return pqc.SuiteSpec{}, pqc.ErrKeyDestroyed
	}
	*dst = k.raw
	return spec, nil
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
		k.mu.RLock()
		alive := !k.destroyed
		k.mu.RUnlock()
		return alive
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
	_, _ = rand.Read(header[wire.StartHeaderSize:])
	dst = append(growAppendBuf(dst, needed), header...)

	var sealed []byte
	if spec.AEAD == pqc.AEADAEGIS256CMT {
		var aadStack [256]byte
		aadIn := boxaead.AppendSingleAAD(aadStack[:0], header, aad)
		var nonceArr [boxaead.SaltSize]byte
		copy(nonceArr[:], header[wire.StartHeaderSize:])
		sealed, err = boxaead.SealAEGIS256CMT(boxaead.AEGIS256CMTOp{
			Key: &raw, Nonce: &nonceArr, AAD: aadIn,
		}, dst, plaintext)
		subtleext.Clear32(&nonceArr)
	} else {
		sealed, err = sealSecretBoxCTX(ctxBoxParams{spec: spec, raw: &raw, header: header, aad: aad}, dst, plaintext)
	}
	if err != nil {
		subtleext.ClearBytes(dst[origLen:])
		return nil, err
	}
	return sealed, nil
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
	body := ciphertext[headerLen:]

	var out []byte
	if spec.AEAD == pqc.AEADAEGIS256CMT {
		var aadStack [256]byte
		aadIn := boxaead.AppendSingleAAD(aadStack[:0], header, aad)
		var nonceArr [boxaead.SaltSize]byte
		copy(nonceArr[:], header[wire.StartHeaderSize:])
		out, err = boxaead.OpenAEGIS256CMT(boxaead.AEGIS256CMTOp{
			Key: &raw, Nonce: &nonceArr, AAD: aadIn,
		}, dst, body)
		subtleext.Clear32(&nonceArr)
	} else {
		out, err = openSecretBoxCTX(ctxBoxParams{spec: spec, raw: &raw, header: header, aad: aad}, dst, body)
	}
	if err != nil {
		wipeFailedAppend(dst, origLen, ptLen)
		return nil, err
	}
	return out, nil
}

// DeterministicKey is a dedicated 256-bit key for deterministic AES-256-GCM-SIV-CTX (suite 0x1A).
// Equal plaintexts under the same key and AAD produce identical ciphertexts; use only for
// key-wrap or deterministic deduplication where equality leakage is explicitly acceptable.
type DeterministicKey struct {
	mu sync.RWMutex
	// +checklocks:mu
	initialized bool
	// +checklocks:mu
	destroyed bool
	// +checklocks:mu
	raw [KeySize]byte
}

// GenerateDeterministicKey generates a fresh random 256-bit DeterministicKey for suite 0x1A.
func GenerateDeterministicKey() (*DeterministicKey, error) {
	k := &DeterministicKey{initialized: true}
	_, _ = rand.Read(k.raw[:])
	return k, nil
}

// NewDeterministicKey wraps a 32-byte raw secret key as a DeterministicKey for suite 0x1A.
func NewDeterministicKey(raw []byte) (*DeterministicKey, error) {
	if len(raw) != KeySize {
		return nil, pqc.ErrInvalidKey
	}
	k := &DeterministicKey{initialized: true}
	copy(k.raw[:], raw)
	return k, nil
}

// UnmarshalDeterministicKey parses a v3 KeyHeader-tagged DeterministicKey (suite 0x1A).
func UnmarshalDeterministicKey(encoded []byte) (*DeterministicKey, error) {
	raw, err := wire.DecodeKeyHeader(encoded, pqc.KeyKindSymKey, pqc.SuiteSecretBoxAES256GCMSIVDetCTX)
	if err != nil {
		return nil, err
	}
	return NewDeterministicKey(raw)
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

// SealOverhead returns DeterministicSealOverhead (50 bytes), or 0 if k is nil.
func (k *DeterministicKey) SealOverhead() int {
	if k == nil {
		return 0
	}
	return DeterministicSealOverhead
}

func (k *DeterministicKey) snapshot(dst *[KeySize]byte) error {
	if k == nil {
		return pqc.ErrInvalidKey
	}
	k.mu.RLock()
	defer k.mu.RUnlock()
	if !k.initialized {
		return pqc.ErrInvalidKey
	}
	if k.destroyed {
		return pqc.ErrKeyDestroyed
	}
	*dst = k.raw
	return nil
}

// Bytes returns a fresh 32-byte copy of k.
func (k *DeterministicKey) Bytes() ([]byte, error) {
	var raw [KeySize]byte
	if err := k.snapshot(&raw); err != nil {
		return nil, err
	}
	out := make([]byte, KeySize)
	copy(out, raw[:])
	subtleext.Clear32(&raw)
	return out, nil
}

// BytesTo copies the 32-byte raw key into dst without heap allocation.
func (k *DeterministicKey) BytesTo(dst []byte) error {
	if len(dst) != KeySize {
		return pqc.ErrShortBuffer
	}
	var raw [KeySize]byte
	if err := k.snapshot(&raw); err != nil {
		return err
	}
	copy(dst, raw[:])
	subtleext.Clear32(&raw)
	return nil
}

// MarshalBinary encodes k in v3 KeyHeader-tagged binary format (34 bytes).
func (k *DeterministicKey) MarshalBinary() ([]byte, error) {
	return k.AppendBinary(nil)
}

// AppendBinary appends the v3 KeyHeader-tagged binary encoding of k to dst.
func (k *DeterministicKey) AppendBinary(dst []byte) ([]byte, error) {
	var raw [KeySize]byte
	defer subtleext.Clear32(&raw)
	if err := k.snapshot(&raw); err != nil {
		return nil, err
	}
	hdr := wire.EncodeKeyHeader(wire.KeyHeader{
		Version: pqc.WireVersion,
		KeyKind: pqc.KeyKindSymKey,
		SuiteID: pqc.SuiteSecretBoxAES256GCMSIVDetCTX,
	})
	dst = append(dst, hdr[:]...)
	return append(dst, raw[:]...), nil
}

// Destroy wipes key material from k. Repeated calls are idempotent.
func (k *DeterministicKey) Destroy() {
	if k == nil {
		return
	}
	k.mu.Lock()
	defer k.mu.Unlock()
	if k.destroyed {
		return
	}
	subtleext.Clear32(&k.raw)
	k.destroyed = true
}

// Equal reports whether other is a non-destroyed DeterministicKey with identical secret bytes.
func (k *DeterministicKey) Equal(other *DeterministicKey) bool {
	if k == nil || other == nil {
		return false
	}
	if k == other {
		k.mu.RLock()
		alive := k.initialized && !k.destroyed
		k.mu.RUnlock()
		return alive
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
	sealed, err := boxaead.SealSingle(boxaead.Op{
		AEADID: pqc.AEADAES256GCMSIVDetCTX, Key: &raw, Nonce: zeroNonce[:], AAD: aadIn,
	}, dst, plaintext)
	if err != nil {
		subtleext.ClearBytes(dst[origLen:])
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
	var zeroNonce [12]byte
	out, err := boxaead.OpenSingle(boxaead.Op{
		AEADID: pqc.AEADAES256GCMSIVDetCTX, Key: &raw, Nonce: zeroNonce[:], AAD: aadIn,
	}, dst, ciphertext[wire.StartHeaderSize:])
	if err != nil {
		wipeFailedAppend(dst, origLen, ptLen)
		return nil, err
	}
	return out, nil
}
