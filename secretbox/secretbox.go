// Package secretbox provides misuse-resistant, key-committing (CMT-4) 256-bit symmetric
// authenticated encryption and STREAM framing.
package secretbox

import (
	"crypto"
	"crypto/rand"
	"crypto/subtle"
	"sync"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/boxaead"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/internal/wire"
)

const (
	// KeySize is the uniform 256-bit symmetric key length across all secretbox suites.
	KeySize = boxaead.SymKeySize
	// DefaultChunkSize is the default STREAM chunk size (64 KiB).
	DefaultChunkSize = 64 * 1024
)

// Suite identifies a vetted 256-bit CMT-4 secretbox suite.
type Suite struct {
	id pqc.SuiteID
}

// SuiteAEGIS256CMT returns suite 0x0001 (AEGIS-256-CMT).
func SuiteAEGIS256CMT() Suite { return Suite{id: pqc.SuiteSecretBoxAEGIS256CMT} }

// SuiteXChaCha20Poly1305CTX returns suite 0x0002 (XChaCha20-Poly1305-CTX).
func SuiteXChaCha20Poly1305CTX() Suite { return Suite{id: pqc.SuiteSecretBoxXChaCha20CTX} }

// SuiteAES256GCMCTX returns suite 0x0003 (AES-256-GCM-CTX, FIPS 140-3 compatible).
func SuiteAES256GCMCTX() Suite { return Suite{id: pqc.SuiteSecretBoxAES256GCMCTX} }

// SuiteAES256GCMSIVCTX returns suite 0x0004 (randomized AES-256-GCM-SIV-CTX).
func SuiteAES256GCMSIVCTX() Suite { return Suite{id: pqc.SuiteSecretBoxAES256GCMSIVCTX} }

// SuiteAES256GCMSIVDetCTX returns suite 0x0005 (deterministic AES-256-GCM-SIV-CTX, SealDeterministic only).
func SuiteAES256GCMSIVDetCTX() Suite { return Suite{id: pqc.SuiteSecretBoxAES256GCMSIVDetCTX} }

// SuiteByID looks up a secretbox suite by SuiteID.
func SuiteByID(id pqc.SuiteID) (Suite, error) {
	spec, ok := pqc.LookupSuiteSpec(id)
	if !ok || spec.SingleKind != pqc.KindSecretBox {
		return Suite{}, pqc.ErrUnsupportedSuite
	}
	return Suite{id: id}, nil
}

func (s Suite) spec() (pqc.SuiteSpec, error) {
	spec, ok := pqc.LookupSuiteSpec(s.id)
	if !ok || spec.SingleKind != pqc.KindSecretBox {
		return pqc.SuiteSpec{}, pqc.ErrUnsupportedSuite
	}
	return spec, nil
}

// ID returns the 16-bit SuiteID of s.
func (s Suite) ID() pqc.SuiteID { return s.id }

// Name returns the canonical suite name.
func (s Suite) Name() string {
	spec, err := s.spec()
	if err != nil {
		return "secretbox-invalid"
	}
	return spec.Name
}

// Key is a 256-bit symmetric key bound to a single secretbox Suite.
type Key struct {
	mu sync.RWMutex
	// +checklocks:mu
	destroyed bool
	suite     Suite
	// +checklocks:mu
	raw [KeySize]byte
}

// GenerateKey generates a random 256-bit key bound to suite s.
func GenerateKey(s Suite) (*Key, error) {
	if _, err := s.spec(); err != nil {
		return nil, err
	}
	k := &Key{suite: s}
	_, _ = rand.Read(k.raw[:])
	return k, nil
}

// NewKey wraps a 32-byte raw secret key bound to suite s.
func NewKey(s Suite, raw []byte) (*Key, error) {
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

// UnmarshalKey parses a GPQK-tagged symmetric key bound to suite s.
func (s Suite) UnmarshalKey(encoded []byte) (*Key, error) {
	if _, err := s.spec(); err != nil {
		return nil, err
	}
	raw, err := wire.DecodeKeyHeader(encoded, pqc.KeyKindSymKey, s.id)
	if err != nil {
		return nil, err
	}
	return NewKey(s, raw)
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

// Bytes returns a fresh 32-byte copy of k, or nil if uninitialized, destroyed, or nil.
func (k *Key) Bytes() []byte {
	if k == nil {
		return nil
	}
	if _, err := k.suite.spec(); err != nil {
		return nil
	}
	k.mu.RLock()
	defer k.mu.RUnlock()
	if k.destroyed {
		return nil
	}
	out := make([]byte, KeySize)
	copy(out, k.raw[:])
	return out
}

// MarshalBinary encodes k in GPQK tagged binary format.
func (k *Key) MarshalBinary() ([]byte, error) {
	if k == nil {
		return nil, pqc.ErrInvalidKey
	}
	if _, err := k.suite.spec(); err != nil {
		return nil, pqc.ErrInvalidKey
	}
	k.mu.RLock()
	defer k.mu.RUnlock()
	if k.destroyed {
		return nil, pqc.ErrKeyDestroyed
	}
	hdr := wire.EncodeKeyHeader(wire.KeyHeader{
		Version: pqc.WireVersion,
		KeyKind: pqc.KeyKindSymKey,
		SuiteID: k.suite.id,
	})
	out := make([]byte, wire.KeyHeaderSize+KeySize)
	copy(out[:wire.KeyHeaderSize], hdr[:])
	copy(out[wire.KeyHeaderSize:], k.raw[:])
	return out, nil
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

// Equal reports whether x is a secretbox.Key with the same suite and secret bytes.
func (k *Key) Equal(x crypto.PrivateKey) bool {
	other, ok := x.(*Key)
	if !ok || k == nil || other == nil {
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

// Seal encrypts and authenticates plaintext with a fresh 32-byte random salt/nonce.
// Deterministic suite 0x0005 is rejected; use SealDeterministic for it.
func Seal(key *Key, plaintext, aad []byte) ([]byte, error) {
	var raw [KeySize]byte
	defer subtleext.Clear32(&raw)
	spec, err := key.snapshot(&raw)
	if err != nil {
		return nil, err
	}
	if spec.ID == pqc.SuiteSecretBoxAES256GCMSIVDetCTX {
		return nil, pqc.ErrUnsupportedSuite
	}
	fh := wire.EncodeFixedHeader(wire.FixedHeader{
		Version: pqc.WireVersion,
		Kind:    pqc.KindSecretBox,
		SuiteID: spec.ID,
		Flags:   spec.RequiredFlags,
	})
	var salt [boxaead.SaltSize]byte
	_, _ = rand.Read(salt[:])

	header := make([]byte, wire.FixedHeaderSize+boxaead.SaltSize)
	copy(header[:wire.FixedHeaderSize], fh[:])
	copy(header[wire.FixedHeaderSize:], salt[:])
	aadIn := boxaead.BuildSingleAAD(header, aad)

	if spec.AEAD == pqc.AEADAEGIS256CMT {
		return boxaead.SealSingle(boxaead.Op{AEADID: spec.AEAD, Key: &raw, Nonce: salt[:], AAD: aadIn}, header, plaintext)
	}
	subkey, nonce, err := boxaead.DeriveSecretBoxKeyNonce(spec.AEAD, fh[:], raw[:], salt[:])
	if err != nil {
		return nil, err
	}
	defer subtleext.Clear32(&subkey)
	defer subtleext.ClearBytes(nonce)
	return boxaead.SealSingle(boxaead.Op{AEADID: spec.AEAD, Key: &subkey, Nonce: nonce, AAD: aadIn}, header, plaintext)
}

// SealDeterministic encrypts plaintext deterministically using suite 0x0005 (AES-256-GCM-SIV-Det-CTX).
// Equal plaintexts under the same key and AAD produce identical ciphertexts.
func SealDeterministic(key *Key, plaintext, aad []byte) ([]byte, error) {
	var raw [KeySize]byte
	defer subtleext.Clear32(&raw)
	spec, err := key.snapshot(&raw)
	if err != nil {
		return nil, err
	}
	if spec.ID != pqc.SuiteSecretBoxAES256GCMSIVDetCTX {
		return nil, pqc.ErrUnsupportedSuite
	}
	fh := wire.EncodeFixedHeader(wire.FixedHeader{
		Version: pqc.WireVersion,
		Kind:    pqc.KindSecretBox,
		SuiteID: spec.ID,
		Flags:   spec.RequiredFlags,
	})
	header := append([]byte(nil), fh[:]...)
	aadIn := boxaead.BuildSingleAAD(header, aad)
	var zeroNonce [12]byte
	return boxaead.SealSingle(boxaead.Op{AEADID: spec.AEAD, Key: &raw, Nonce: zeroNonce[:], AAD: aadIn}, header, plaintext)
}

// Open verifies and decrypts a single-shot secretbox packet produced by Seal or SealDeterministic.
func Open(key *Key, ciphertext, aad []byte) ([]byte, error) {
	var raw [KeySize]byte
	defer subtleext.Clear32(&raw)
	spec, err := key.snapshot(&raw)
	if err != nil {
		return nil, err
	}
	if _, _, err := wire.ValidateSingleHeader(ciphertext, spec.ID); err != nil {
		return nil, err
	}
	headerLen := wire.FixedHeaderSize + spec.EncOrSaltSize
	if len(ciphertext) < headerLen+spec.TagSize {
		return nil, pqc.ErrOpenFailed
	}
	header := ciphertext[:headerLen]
	body := ciphertext[headerLen:]
	aadIn := boxaead.BuildSingleAAD(header, aad)

	if spec.ID == pqc.SuiteSecretBoxAES256GCMSIVDetCTX {
		var zeroNonce [12]byte
		return boxaead.OpenSingle(boxaead.Op{AEADID: spec.AEAD, Key: &raw, Nonce: zeroNonce[:], AAD: aadIn}, nil, body)
	}
	salt := header[wire.FixedHeaderSize:]
	if spec.AEAD == pqc.AEADAEGIS256CMT {
		return boxaead.OpenSingle(boxaead.Op{AEADID: spec.AEAD, Key: &raw, Nonce: salt, AAD: aadIn}, nil, body)
	}
	subkey, nonce, err := boxaead.DeriveSecretBoxKeyNonce(spec.AEAD, header[:wire.FixedHeaderSize], raw[:], salt)
	if err != nil {
		return nil, pqc.ErrOpenFailed
	}
	defer subtleext.Clear32(&subkey)
	defer subtleext.ClearBytes(nonce)
	return boxaead.OpenSingle(boxaead.Op{AEADID: spec.AEAD, Key: &subkey, Nonce: nonce, AAD: aadIn}, nil, body)
}
