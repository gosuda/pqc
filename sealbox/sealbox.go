// Package sealbox provides anonymous-sender, recipient-authenticated post-quantum
// public-key encryption (single-shot and STREAM) built on RFC 9370-inspired serial
// cascaded hybrid KEM envelopes and single-pass CMT-4 AEAD DEM.
package sealbox

import (
	"crypto"
	"sync"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/boxaead"
	"gosuda.org/pqc/internal/cascade"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/internal/wire"
	"gosuda.org/pqc/kem/mlkem"
)

// DefaultChunkSize is the default sealstream plaintext chunk size (64 KiB).
const DefaultChunkSize = 64 * 1024

// Suite represents a validated serial cascaded sealbox cryptographic suite.
type Suite struct {
	prof cascade.Profile
}

func mlkem1024Stage() pqc.StageKEM {
	params := mlkem.MLKEM1024()
	return pqc.StageKEM{
		Name:           params.String(),
		SeedSize:       mlkem.SeedSize,
		PublicKeySize:  params.PublicKeySize(),
		CiphertextSize: params.CiphertextSize(),
		SharedKeySize:  params.SharedKeySize(),
		DerivePublicKey: func(seed []byte) ([]byte, error) {
			sk, err := mlkem.NewPrivateKey(params, seed)
			if err != nil {
				return nil, err
			}
			defer sk.Destroy()
			return sk.PublicKey().Bytes(), nil
		},
		ExpandPrivateKey: func(seed []byte) (any, error) {
			return mlkem.NewPrivateKey(params, seed)
		},
		DestroyPrivateKey: func(sk any) {
			if k, ok := sk.(*mlkem.PrivateKey); ok {
				k.Destroy()
			}
		},
		Encapsulate: func(pk []byte) ([]byte, []byte, error) {
			pub, err := mlkem.NewPublicKey(params, pk)
			if err != nil {
				return nil, nil, err
			}
			ss, ct := pub.Encapsulate()
			return ss, ct, nil
		},
		Decapsulate: func(sk any, ct []byte) ([]byte, error) {
			k, ok := sk.(*mlkem.PrivateKey)
			if !ok {
				return nil, pqc.ErrInvalidKey
			}
			return k.Decapsulate(ct)
		},
	}
}

func builtInSuite(id pqc.SuiteID) Suite {
	spec, _ := pqc.LookupSuiteSpec(id)
	return Suite{
		prof: cascade.Profile{
			Spec:      spec,
			Classical: spec.ClassicalKEM,
			AEAD:      spec.AEAD,
			Stages:    []pqc.StageKEM{mlkem1024Stage()},
		},
	}
}

// SuiteX448MLKEM1024AEGIS256 returns the default root suite 0x0111 (X448 -> ML-KEM-1024 -> AEGIS-256-CMT).
func SuiteX448MLKEM1024AEGIS256() Suite { return builtInSuite(pqc.SuiteSealBoxX448MLKEM1024AEGIS256) }

// SuiteP384MLKEM1024AES256GCM returns the NIST/FIPS suite 0x0112 (P-384 -> ML-KEM-1024 -> AES-256-GCM-CTX).
func SuiteP384MLKEM1024AES256GCM() Suite { return builtInSuite(pqc.SuiteSealBoxP384MLKEM1024AES256GCM) }

// SuiteP521MLKEM1024AEGIS256 returns suite 0x0113 (P-521 -> ML-KEM-1024 -> AEGIS-256-CMT).
func SuiteP521MLKEM1024AEGIS256() Suite { return builtInSuite(pqc.SuiteSealBoxP521MLKEM1024AEGIS256) }

// SuiteX448MLKEM1024XChaCha returns suite 0x0114 (X448 -> ML-KEM-1024 -> XChaCha20-Poly1305-CTX).
func SuiteX448MLKEM1024XChaCha() Suite { return builtInSuite(pqc.SuiteSealBoxX448MLKEM1024XChaCha) }

// SuiteByID looks up a built-in Tier 1 serial cascaded sealbox suite by SuiteID.
func SuiteByID(id pqc.SuiteID) (Suite, error) {
	switch id {
	case pqc.SuiteSealBoxX448MLKEM1024AEGIS256:
		return SuiteX448MLKEM1024AEGIS256(), nil
	case pqc.SuiteSealBoxP384MLKEM1024AES256GCM:
		return SuiteP384MLKEM1024AES256GCM(), nil
	case pqc.SuiteSealBoxP521MLKEM1024AEGIS256:
		return SuiteP521MLKEM1024AEGIS256(), nil
	case pqc.SuiteSealBoxX448MLKEM1024XChaCha:
		return SuiteX448MLKEM1024XChaCha(), nil
	default:
		return Suite{}, pqc.ErrUnsupportedSuite
	}
}

// NewCascadedSuite constructs a validated 2-stage or 3-stage serial cascaded sealbox Suite
// against the immutable root SuiteSpec table without any global registration.
func NewCascadedSuite(spec pqc.SuiteSpec, classical pqc.ClassicalKEMID, aead pqc.AEADID, stages ...pqc.StageKEM) (Suite, error) {
	regSpec, ok := pqc.LookupSuiteSpec(spec.ID)
	if !ok || regSpec.SingleKind != pqc.KindSealBox {
		return Suite{}, pqc.ErrUnsupportedSuite
	}
	if regSpec != spec {
		return Suite{}, pqc.ErrSuiteMismatch
	}
	prof := cascade.Profile{
		Spec:      regSpec,
		Classical: classical,
		AEAD:      aead,
		Stages:    append([]pqc.StageKEM(nil), stages...),
	}
	if err := cascade.ValidateProfile(prof); err != nil {
		return Suite{}, err
	}
	return Suite{prof: prof}, nil
}

func (s Suite) valid() bool {
	return s.prof.Spec.ID != 0 && len(s.prof.Stages) > 0
}

// ID returns the 16-bit SuiteID of s.
func (s Suite) ID() pqc.SuiteID { return s.prof.Spec.ID }

// Name returns the canonical suite name, or "sealbox-invalid" for zero/invalid suites.
func (s Suite) Name() string {
	if !s.valid() {
		return "sealbox-invalid"
	}
	return s.prof.Spec.Name
}

// Spec returns the immutable SuiteSpec metadata for s.
func (s Suite) Spec() pqc.SuiteSpec { return s.prof.Spec }

// SealOverhead returns the exact byte overhead added by Seal, or 0 for invalid suites.
func (s Suite) SealOverhead() int {
	if !s.valid() {
		return 0
	}
	return wire.FixedHeaderSize + s.prof.Spec.EncOrSaltSize + s.prof.Spec.TagSize
}

// PublicKey is an immutable recipient public key bound to a sealbox Suite.
type PublicKey struct {
	suite Suite
	raw   *cascade.PublicKey
}

// Suite returns the Suite bound to pk.
func (pk *PublicKey) Suite() Suite {
	if pk == nil {
		return Suite{}
	}
	return pk.suite
}

// SuiteID returns the SuiteID bound to pk.
func (pk *PublicKey) SuiteID() pqc.SuiteID {
	if pk == nil {
		return 0
	}
	return pk.suite.prof.Spec.ID
}

// MarshalBinary encodes pk in GPQK tagged binary format (KeyKindSealPK = 0x01).
func (pk *PublicKey) MarshalBinary() ([]byte, error) {
	return pk.AppendBinary(nil)
}

// AppendBinary appends the GPQK tagged binary encoding of pk to dst.
func (pk *PublicKey) AppendBinary(dst []byte) ([]byte, error) {
	if pk == nil || !pk.suite.valid() || pk.raw == nil {
		return nil, pqc.ErrInvalidKey
	}
	hdr := wire.EncodeKeyHeader(wire.KeyHeader{
		Version: pqc.WireVersion,
		KeyKind: pqc.KeyKindSealPK,
		SuiteID: pk.suite.prof.Spec.ID,
	})
	dst = append(dst, hdr[:]...)
	return append(dst, pk.raw.Raw...), nil
}

// Equal reports whether x is a sealbox.PublicKey with identical SuiteID and key material.
func (pk *PublicKey) Equal(x crypto.PublicKey) bool {
	other, ok := x.(*PublicKey)
	if !ok || pk == nil || other == nil || pk.raw == nil || other.raw == nil {
		return false
	}
	return pk.suite.prof.Spec.ID == other.suite.prof.Spec.ID && pk.raw.Equal(other.raw)
}

// UnmarshalPublicKey parses a GPQK-encoded sealbox public key for suite s.
func (s Suite) UnmarshalPublicKey(encoded []byte) (*PublicKey, error) {
	if !s.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	rawBytes, err := wire.DecodeKeyHeader(encoded, pqc.KeyKindSealPK, s.prof.Spec.ID)
	if err != nil {
		return nil, err
	}
	raw, err := cascade.ParsePublicKey(s.prof, rawBytes)
	if err != nil {
		return nil, err
	}
	return &PublicKey{suite: s, raw: raw}, nil
}

// PrivateKey is a recipient private key bound to a sealbox Suite with concurrent-safe Destroy().
type PrivateKey struct {
	mu sync.RWMutex
	// +checklocks:mu
	destroyed bool
	suite     Suite
	// +checklocks:mu
	raw *cascade.PrivateKey
	pub *PublicKey
}

// GenerateKey generates a fresh sealbox recipient keypair for suite s.
func GenerateKey(s Suite) (*PrivateKey, error) {
	if !s.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	raw, err := cascade.GeneratePrivateKey(s.prof)
	if err != nil {
		return nil, err
	}
	return &PrivateKey{
		suite: s,
		raw:   raw,
		pub:   &PublicKey{suite: s, raw: raw.PublicKey()},
	}, nil
}

// UnmarshalPrivateKey parses a 40-byte GPQK-encoded master-seed sealbox private key for suite s.
func (s Suite) UnmarshalPrivateKey(encoded []byte) (*PrivateKey, error) {
	if !s.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	rawBytes, err := wire.DecodeKeyHeader(encoded, pqc.KeyKindSealSK, s.prof.Spec.ID)
	if err != nil {
		return nil, err
	}
	raw, err := cascade.ExpandPrivateKey(s.prof, rawBytes)
	if err != nil {
		return nil, err
	}
	return &PrivateKey{
		suite: s,
		raw:   raw,
		pub:   &PublicKey{suite: s, raw: raw.PublicKey()},
	}, nil
}

// Suite returns the Suite bound to sk.
func (sk *PrivateKey) Suite() Suite {
	if sk == nil {
		return Suite{}
	}
	return sk.suite
}

// SuiteID returns the SuiteID bound to sk.
func (sk *PrivateKey) SuiteID() pqc.SuiteID {
	if sk == nil {
		return 0
	}
	return sk.suite.prof.Spec.ID
}

// PublicKey returns the immutable recipient PublicKey corresponding to sk.
func (sk *PrivateKey) PublicKey() *PublicKey {
	if sk == nil {
		return nil
	}
	return sk.pub
}

// MarshalBinary encodes sk in 40-byte GPQK master-seed format (KeyKindSealSK = 0x02).
func (sk *PrivateKey) MarshalBinary() ([]byte, error) {
	return sk.AppendBinary(nil)
}

// AppendBinary appends the 40-byte GPQK master-seed encoding of sk to dst.
func (sk *PrivateKey) AppendBinary(dst []byte) ([]byte, error) {
	if sk == nil || !sk.suite.valid() {
		return nil, pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed {
		return nil, pqc.ErrKeyDestroyed
	}
	if sk.raw == nil {
		return nil, pqc.ErrInvalidKey
	}
	seed, err := sk.raw.MasterSeed()
	if err != nil {
		return nil, err
	}
	defer subtleext.Clear32(&seed)
	hdr := wire.EncodeKeyHeader(wire.KeyHeader{
		Version: pqc.WireVersion,
		KeyKind: pqc.KeyKindSealSK,
		SuiteID: sk.suite.prof.Spec.ID,
	})
	dst = append(dst, hdr[:]...)
	return append(dst, seed[:]...), nil
}

// Destroy wipes private key material from sk. Repeated calls are idempotent.
func (sk *PrivateKey) Destroy() {
	if sk == nil {
		return
	}
	sk.mu.Lock()
	defer sk.mu.Unlock()
	if sk.destroyed {
		return
	}
	if sk.raw != nil {
		sk.raw.Destroy()
		sk.raw = nil
	}
	sk.destroyed = true
}

// Equal reports whether x is a sealbox.PrivateKey with identical SuiteID and secret material.
func (sk *PrivateKey) Equal(x crypto.PrivateKey) bool {
	other, ok := x.(*PrivateKey)
	if !ok || sk == nil || other == nil {
		return false
	}
	if sk == other {
		sk.mu.RLock()
		alive := !sk.destroyed && sk.raw != nil
		sk.mu.RUnlock()
		return alive
	}
	if sk.suite.prof.Spec.ID != other.suite.prof.Spec.ID {
		return false
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	other.mu.RLock()
	defer other.mu.RUnlock()
	if sk.destroyed || other.destroyed || sk.raw == nil || other.raw == nil {
		return false
	}
	return sk.raw.Equal(other.raw)
}

func (sk *PrivateKey) checkAlive() error {
	if sk == nil || !sk.suite.valid() {
		return pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed {
		return pqc.ErrKeyDestroyed
	}
	if sk.raw == nil {
		return pqc.ErrInvalidKey
	}
	return nil
}

// Seal encrypts plaintext to recipient pk using the serial cascaded header envelope and single-pass CMT-4 DEM.
func Seal(pk *PublicKey, plaintext, aad []byte) ([]byte, error) {
	if pk == nil || !pk.suite.valid() || pk.raw == nil {
		return nil, pqc.ErrInvalidKey
	}
	spec := pk.suite.prof.Spec
	fh := wire.EncodeFixedHeader(wire.FixedHeader{
		Version: pqc.WireVersion,
		Kind:    pqc.KindSealBox,
		SuiteID: spec.ID,
		Flags:   spec.RequiredFlags,
	})
	sr, err := cascade.SealHeader(pk.raw, cascade.HeaderParams{
		Header9: fh[:],
		UserAAD: aad,
	})
	if err != nil {
		return nil, err
	}
	defer sr.Destroy()

	out := make([]byte, wire.FixedHeaderSize+len(sr.Enc), wire.FixedHeaderSize+len(sr.Enc)+len(plaintext)+spec.TagSize)
	copy(out[:wire.FixedHeaderSize], fh[:])
	copy(out[wire.FixedHeaderSize:], sr.Enc)
	return boxaead.SealSingle(boxaead.Op{
		AEADID: spec.AEAD,
		Key:    &sr.DEMKey,
		Nonce:  sr.DEMNonce,
		AAD:    sr.TranscriptHash[:],
	}, out, plaintext)
}

// Open decrypts and authenticates a single-shot sealbox ciphertext using recipient private key sk.
func Open(sk *PrivateKey, ciphertext, aad []byte) ([]byte, error) {
	if err := sk.checkAlive(); err != nil {
		return nil, err
	}
	spec := sk.suite.prof.Spec
	if _, _, err := wire.ValidateSingleHeader(ciphertext, spec.ID); err != nil {
		return nil, err
	}
	headerLen := wire.FixedHeaderSize + spec.EncOrSaltSize
	if len(ciphertext) < headerLen+spec.TagSize {
		return nil, pqc.ErrOpenFailed
	}
	header := ciphertext[:headerLen]
	enc := header[wire.FixedHeaderSize:]
	body := ciphertext[headerLen:]

	sk.mu.RLock()
	if sk.destroyed {
		sk.mu.RUnlock()
		return nil, pqc.ErrKeyDestroyed
	}
	if sk.raw == nil {
		sk.mu.RUnlock()
		return nil, pqc.ErrInvalidKey
	}
	or, err := cascade.OpenHeader(sk.raw, enc, cascade.HeaderParams{
		Header9: header[:wire.FixedHeaderSize],
		UserAAD: aad,
	})
	sk.mu.RUnlock()
	if err != nil {
		return nil, err
	}
	defer or.Destroy()

	return boxaead.OpenSingle(boxaead.Op{
		AEADID: spec.AEAD,
		Key:    &or.DEMKey,
		Nonce:  or.DEMNonce,
		AAD:    or.TranscriptHash[:],
	}, nil, body)
}
