// Package psk implements deniable pre-shared-key authenticated post-quantum boxes
// using RFC 9370-inspired serial cascaded KEM envelopes with early (ck_0) and late
// (ck_final) PSK mixing + CMT-4 AEAD DEM (Kind = 0x07).
package psk

import (
	"crypto"
	"crypto/rand"
	"crypto/subtle"
	"sync"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/boxaead"
	"gosuda.org/pqc/internal/cascade"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/internal/wire"
	"gosuda.org/pqc/kem/mlkem"
)

// PSKSize is the required 32-byte pre-shared key size.
const PSKSize = 32

// Suite represents a validated serial cascaded authbox/psk suite.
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

// SuiteX448MLKEM1024AEGIS256 returns the default authbox/psk suite 0x0291.
func SuiteX448MLKEM1024AEGIS256() Suite {
	return builtInSuite(pqc.SuiteAuthBoxPSKX448MLKEM1024AEGIS256)
}

// SuiteP384MLKEM1024AES256GCM returns the NIST/FIPS authbox/psk suite 0x0292.
func SuiteP384MLKEM1024AES256GCM() Suite {
	return builtInSuite(pqc.SuiteAuthBoxPSKP384MLKEM1024AES256GCM)
}

// SuiteByID looks up a built-in Tier 1 authbox/psk suite by SuiteID.
func SuiteByID(id pqc.SuiteID) (Suite, error) {
	switch id {
	case pqc.SuiteAuthBoxPSKX448MLKEM1024AEGIS256:
		return SuiteX448MLKEM1024AEGIS256(), nil
	case pqc.SuiteAuthBoxPSKP384MLKEM1024AES256GCM:
		return SuiteP384MLKEM1024AES256GCM(), nil
	default:
		return Suite{}, pqc.ErrUnsupportedSuite
	}
}

// NewCascadedSuite constructs a validated serial cascaded authbox/psk Suite.
func NewCascadedSuite(spec pqc.SuiteSpec, classical pqc.ClassicalKEMID, aead pqc.AEADID, stages ...pqc.StageKEM) (Suite, error) {
	regSpec, ok := pqc.LookupSuiteSpec(spec.ID)
	if !ok || regSpec.SingleKind != pqc.KindAuthBoxPSK {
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

// Name returns the canonical suite name, or "psk-invalid" for zero/invalid suites.
func (s Suite) Name() string {
	if !s.valid() {
		return "psk-invalid"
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

// PSK holds a dedicated 32-byte pre-shared key (KeyKindAuthPSK = 0x08).
type PSK struct {
	mu sync.RWMutex
	// +checklocks:mu
	destroyed bool
	suite     Suite
	// +checklocks:mu
	raw [PSKSize]byte
}

// GeneratePSK generates a fresh random 32-byte PSK bound to suite s.
func GeneratePSK(s Suite) (*PSK, error) {
	if !s.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	k := &PSK{suite: s}
	_, _ = rand.Read(k.raw[:])
	return k, nil
}

// NewPSK wraps a 32-byte pre-shared key bound to suite s.
func NewPSK(s Suite, raw []byte) (*PSK, error) {
	if !s.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	if len(raw) != PSKSize {
		return nil, pqc.ErrInvalidKey
	}
	k := &PSK{suite: s}
	copy(k.raw[:], raw)
	return k, nil
}

// UnmarshalPSK parses a GPQK-tagged PSK (KeyKindAuthPSK = 0x08) for suite s.
func (s Suite) UnmarshalPSK(encoded []byte) (*PSK, error) {
	if !s.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	raw, err := wire.DecodeKeyHeader(encoded, pqc.KeyKindAuthPSK, s.prof.Spec.ID)
	if err != nil {
		return nil, err
	}
	return NewPSK(s, raw)
}

// Suite returns the Suite bound to k.
func (k *PSK) Suite() Suite {
	if k == nil {
		return Suite{}
	}
	return k.suite
}

// SuiteID returns the SuiteID bound to k.
func (k *PSK) SuiteID() pqc.SuiteID {
	if k == nil {
		return 0
	}
	return k.suite.prof.Spec.ID
}

// Bytes returns a fresh 32-byte copy of k.
func (k *PSK) Bytes() ([]byte, error) {
	var raw [PSKSize]byte
	if err := k.snapshot(&raw); err != nil {
		return nil, err
	}
	out := make([]byte, PSKSize)
	copy(out, raw[:])
	subtleext.Clear32(&raw)
	return out, nil
}

// BytesTo copies the 32-byte raw PSK into dst without heap allocation.
func (k *PSK) BytesTo(dst []byte) error {
	if len(dst) != PSKSize {
		return pqc.ErrShortBuffer
	}
	var raw [PSKSize]byte
	if err := k.snapshot(&raw); err != nil {
		return err
	}
	copy(dst, raw[:])
	subtleext.Clear32(&raw)
	return nil
}

// MarshalBinary encodes k in GPQK tagged binary format (KeyKindAuthPSK = 0x08).
func (k *PSK) MarshalBinary() ([]byte, error) {
	return k.AppendBinary(nil)
}

// AppendBinary appends the GPQK tagged binary encoding of k to dst.
func (k *PSK) AppendBinary(dst []byte) ([]byte, error) {
	var raw [PSKSize]byte
	defer subtleext.Clear32(&raw)
	if err := k.snapshot(&raw); err != nil {
		return nil, err
	}
	return appendGPQK(dst, pqc.KeyKindAuthPSK, k.suite.prof.Spec.ID, raw[:]), nil
}

// Destroy wipes PSK material from k.
func (k *PSK) Destroy() {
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

func (k *PSK) snapshot(dst *[PSKSize]byte) error {
	if k == nil || !k.suite.valid() {
		return pqc.ErrInvalidKey
	}
	k.mu.RLock()
	defer k.mu.RUnlock()
	if k.destroyed {
		return pqc.ErrKeyDestroyed
	}
	*dst = k.raw
	return nil
}

// Equal reports whether x is a PSK with identical SuiteID and secret bytes.
func (k *PSK) Equal(x crypto.PrivateKey) bool {
	other, ok := x.(*PSK)
	if !ok || k == nil || other == nil {
		return false
	}
	if k == other {
		if !k.suite.valid() {
			return false
		}
		k.mu.RLock()
		alive := !k.destroyed
		k.mu.RUnlock()
		return alive
	}
	if k.suite.prof.Spec.ID != other.suite.prof.Spec.ID {
		return false
	}
	var a, b [PSKSize]byte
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

// RecipientPublicKey is a dedicated PSK-mode recipient KEM public key (KeyKindAuthPSKRecipPK = 0x09).
type RecipientPublicKey struct {
	suite Suite
	raw   *cascade.PublicKey
}

// Suite returns the Suite bound to pk.
func (pk *RecipientPublicKey) Suite() Suite {
	if pk == nil {
		return Suite{}
	}
	return pk.suite
}

// SuiteID returns the SuiteID bound to pk.
func (pk *RecipientPublicKey) SuiteID() pqc.SuiteID {
	if pk == nil {
		return 0
	}
	return pk.suite.prof.Spec.ID
}

// MarshalBinary encodes pk in GPQK tagged binary format (KeyKindAuthPSKRecipPK = 0x09).
func (pk *RecipientPublicKey) MarshalBinary() ([]byte, error) {
	return pk.AppendBinary(nil)
}

// AppendBinary appends the GPQK tagged binary encoding of pk to dst.
func (pk *RecipientPublicKey) AppendBinary(dst []byte) ([]byte, error) {
	if pk == nil || !pk.suite.valid() || pk.raw == nil {
		return nil, pqc.ErrInvalidKey
	}
	return appendGPQK(dst, pqc.KeyKindAuthPSKRecipPK, pk.suite.prof.Spec.ID, pk.raw.Raw), nil
}

// Equal reports whether x is a RecipientPublicKey with identical SuiteID and bytes.
func (pk *RecipientPublicKey) Equal(x crypto.PublicKey) bool {
	other, ok := x.(*RecipientPublicKey)
	if !ok || pk == nil || other == nil || pk.raw == nil || other.raw == nil {
		return false
	}
	return pk.suite.prof.Spec.ID == other.suite.prof.Spec.ID && pk.raw.Equal(other.raw)
}

// UnmarshalRecipientPublicKey parses a GPQK-tagged RecipientPublicKey (0x09) for suite s.
func (s Suite) UnmarshalRecipientPublicKey(encoded []byte) (*RecipientPublicKey, error) {
	if !s.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	rawBytes, err := wire.DecodeKeyHeader(encoded, pqc.KeyKindAuthPSKRecipPK, s.prof.Spec.ID)
	if err != nil {
		return nil, err
	}
	raw, err := cascade.ParsePublicKey(s.prof, rawBytes)
	if err != nil {
		return nil, err
	}
	return &RecipientPublicKey{suite: s, raw: raw}, nil
}

// RecipientPrivateKey is a dedicated PSK-mode recipient KEM private key (KeyKindAuthPSKRecipSK = 0x0A).
type RecipientPrivateKey struct {
	mu sync.RWMutex
	// +checklocks:mu
	destroyed bool
	suite     Suite
	// +checklocks:mu
	raw *cascade.PrivateKey
	pub *RecipientPublicKey
}

// GenerateRecipientKey generates a fresh recipient KEM keypair for suite s.
func GenerateRecipientKey(s Suite) (*RecipientPrivateKey, error) {
	if !s.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	raw, err := cascade.GeneratePrivateKey(s.prof)
	if err != nil {
		return nil, err
	}
	return &RecipientPrivateKey{
		suite: s,
		raw:   raw,
		pub:   &RecipientPublicKey{suite: s, raw: raw.PublicKey()},
	}, nil
}

// UnmarshalRecipientPrivateKey parses a 40-byte GPQK-tagged RecipientPrivateKey (0x0A) for suite s.
func (s Suite) UnmarshalRecipientPrivateKey(encoded []byte) (*RecipientPrivateKey, error) {
	if !s.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	rawBytes, err := wire.DecodeKeyHeader(encoded, pqc.KeyKindAuthPSKRecipSK, s.prof.Spec.ID)
	if err != nil {
		return nil, err
	}
	raw, err := cascade.ExpandPrivateKey(s.prof, rawBytes)
	if err != nil {
		return nil, err
	}
	return &RecipientPrivateKey{
		suite: s,
		raw:   raw,
		pub:   &RecipientPublicKey{suite: s, raw: raw.PublicKey()},
	}, nil
}

// Suite returns the Suite bound to sk.
func (sk *RecipientPrivateKey) Suite() Suite {
	if sk == nil {
		return Suite{}
	}
	return sk.suite
}

// SuiteID returns the SuiteID bound to sk.
func (sk *RecipientPrivateKey) SuiteID() pqc.SuiteID {
	if sk == nil {
		return 0
	}
	return sk.suite.prof.Spec.ID
}

// PublicKey returns the immutable RecipientPublicKey corresponding to sk.
func (sk *RecipientPrivateKey) PublicKey() *RecipientPublicKey {
	if sk == nil {
		return nil
	}
	return sk.pub
}

// MarshalBinary encodes sk in 40-byte GPQK master-seed format (KeyKindAuthPSKRecipSK = 0x0A).
func (sk *RecipientPrivateKey) MarshalBinary() ([]byte, error) {
	return sk.AppendBinary(nil)
}

// AppendBinary appends the 40-byte GPQK master-seed encoding of sk to dst.
func (sk *RecipientPrivateKey) AppendBinary(dst []byte) ([]byte, error) {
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
	return appendGPQK(dst, pqc.KeyKindAuthPSKRecipSK, sk.suite.prof.Spec.ID, seed[:]), nil
}

// Destroy wipes private key material from sk.
func (sk *RecipientPrivateKey) Destroy() {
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

// Equal reports whether x is a RecipientPrivateKey with identical SuiteID and secret material.
func (sk *RecipientPrivateKey) Equal(x crypto.PrivateKey) bool {
	other, ok := x.(*RecipientPrivateKey)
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

func (sk *RecipientPrivateKey) checkAlive() error {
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

// Seal encrypts and authenticates plaintext using early + late PSK mixing over the serial cascaded KEM envelope.
func Seal(key *PSK, recipPK *RecipientPublicKey, pskID, plaintext, aad []byte) ([]byte, error) {
	var pskRaw [PSKSize]byte
	defer subtleext.Clear32(&pskRaw)
	if err := validatePSKSealArgs(recipPK, key, pskID, &pskRaw); err != nil {
		return nil, err
	}
	spec := recipPK.suite.prof.Spec
	fh := wire.EncodeFixedHeader(wire.FixedHeader{
		Version: pqc.WireVersion,
		Kind:    pqc.KindAuthBoxPSK,
		SuiteID: spec.ID,
		Flags:   spec.RequiredFlags,
	})
	sr, err := cascade.SealHeader(recipPK.raw, cascade.HeaderParams{
		Header9: fh[:],
		UserAAD: aad,
		PSK:     pskRaw[:],
		PSKID:   pskID,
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

func validatePSKSealArgs(recipPK *RecipientPublicKey, preSharedKey *PSK, pskID []byte, dst *[PSKSize]byte) error {
	if recipPK == nil || !recipPK.suite.valid() || recipPK.raw == nil {
		return pqc.ErrInvalidKey
	}
	if preSharedKey == nil || !preSharedKey.suite.valid() {
		return pqc.ErrInvalidKey
	}
	if err := preSharedKey.snapshot(dst); err != nil {
		return err
	}
	if recipPK.suite.prof.Spec.ID != preSharedKey.suite.prof.Spec.ID {
		subtleext.Clear32(dst)
		return pqc.ErrSuiteMismatch
	}
	if len(pskID) == 0 {
		subtleext.Clear32(dst)
		return pqc.ErrInvalidInput
	}
	return nil
}

// Open decrypts and authenticates an authbox/psk ciphertext, gating Stage 0 via early ck_0 PSK mixing.
func Open(key *PSK, recipSK *RecipientPrivateKey, pskID, ciphertext, aad []byte) ([]byte, error) {
	var pskRaw [PSKSize]byte
	defer subtleext.Clear32(&pskRaw)
	if err := key.snapshot(&pskRaw); err != nil {
		return nil, err
	}
	headerLen, err := validatePSKOpenArgs(recipSK, key, pskID, ciphertext)
	if err != nil {
		return nil, err
	}
	spec := recipSK.suite.prof.Spec
	header := ciphertext[:headerLen]
	body := ciphertext[headerLen:]

	recipSK.mu.RLock()
	if recipSK.destroyed {
		recipSK.mu.RUnlock()
		return nil, pqc.ErrKeyDestroyed
	}
	if recipSK.raw == nil {
		recipSK.mu.RUnlock()
		return nil, pqc.ErrInvalidKey
	}
	or, err := cascade.OpenHeader(recipSK.raw, header[wire.FixedHeaderSize:], cascade.HeaderParams{
		Header9: header[:wire.FixedHeaderSize],
		UserAAD: aad,
		PSK:     pskRaw[:],
		PSKID:   pskID,
	})
	recipSK.mu.RUnlock()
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

func validatePSKOpenArgs(recipSK *RecipientPrivateKey, preSharedKey *PSK, pskID, ciphertext []byte) (int, error) {
	if err := recipSK.checkAlive(); err != nil {
		return 0, err
	}
	if preSharedKey == nil || !preSharedKey.suite.valid() {
		return 0, pqc.ErrInvalidKey
	}
	if recipSK.suite.prof.Spec.ID != preSharedKey.suite.prof.Spec.ID {
		return 0, pqc.ErrSuiteMismatch
	}
	if len(pskID) == 0 {
		return 0, pqc.ErrInvalidInput
	}
	spec := recipSK.suite.prof.Spec
	if _, _, err := wire.ValidateSingleHeader(ciphertext, spec.ID); err != nil {
		return 0, err
	}
	headerLen := wire.FixedHeaderSize + spec.EncOrSaltSize
	if len(ciphertext) < headerLen+spec.TagSize {
		return 0, pqc.ErrOpenFailed
	}
	return headerLen, nil
}

func appendGPQK(dst []byte, kind pqc.KeyKind, suiteID pqc.SuiteID, raw []byte) []byte {
	hdr := wire.EncodeKeyHeader(wire.KeyHeader{
		Version: pqc.WireVersion,
		KeyKind: kind,
		SuiteID: suiteID,
	})
	dst = append(dst, hdr[:]...)
	return append(dst, raw...)
}
