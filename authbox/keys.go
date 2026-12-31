package authbox

import (
	"crypto"
	"crypto/subtle"
	"sync"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/cascade"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/internal/wire"
)

// VerifyKey is an immutable sender signature verification key (KeyKindAuthVK = 0x4).
type VerifyKey struct {
	suite    Suite
	raw      crypto.PublicKey
	rawBytes []byte
}

func newVerifyKey(s Suite, raw crypto.PublicKey) (*VerifyKey, error) {
	if raw == nil {
		return nil, pqc.ErrInvalidKey
	}
	b, err := s.sig.publicKeyBytes(raw)
	if err != nil || len(b) != s.prof.Spec.SigPKSize {
		return nil, pqc.ErrInvalidKey
	}
	cp := append([]byte(nil), b...)
	return &VerifyKey{
		suite:    s,
		raw:      raw,
		rawBytes: cp,
	}, nil
}

// Suite returns the Suite bound to vk.
func (vk *VerifyKey) Suite() Suite {
	if vk == nil {
		return Suite{}
	}
	return vk.suite
}

// SuiteID returns the SuiteID bound to vk.
func (vk *VerifyKey) SuiteID() pqc.SuiteID {
	if vk == nil {
		return 0
	}
	return vk.suite.prof.Spec.ID
}

// Security returns the security metadata for vk's suite, or a zero value if vk is nil or invalid.
func (vk *VerifyKey) Security() pqc.Security {
	if vk == nil {
		return pqc.Security{}
	}
	return vk.suite.Security()
}

// MarshalBinary encodes vk in v3 KeyHeader-tagged binary format (KeyKindAuthVK = 0x4).
func (vk *VerifyKey) MarshalBinary() ([]byte, error) {
	return vk.AppendBinary(nil)
}

// AppendBinary appends the v3 KeyHeader-tagged binary encoding of vk to dst.
func (vk *VerifyKey) AppendBinary(dst []byte) ([]byte, error) {
	if vk == nil || !vk.suite.valid() || vk.raw == nil {
		return nil, pqc.ErrInvalidKey
	}
	return appendKeyHeader(dst, pqc.KeyKindAuthVK, vk.suite.prof.Spec.ID, vk.rawBytes), nil
}

// Equal reports whether x is a VerifyKey with the same SuiteID and bytes.
func (vk *VerifyKey) Equal(x crypto.PublicKey) bool {
	other, ok := x.(*VerifyKey)
	if !ok || vk == nil || other == nil || !vk.suite.valid() || vk.raw == nil || other.raw == nil || vk.suite.prof.Spec.ID != other.suite.prof.Spec.ID {
		return false
	}
	return subtle.ConstantTimeCompare(vk.rawBytes, other.rawBytes) == 1
}

// UnmarshalVerifyKey parses a v3 KeyHeader-tagged sender VerifyKey for suite s.
func (s Suite) UnmarshalVerifyKey(encoded []byte) (*VerifyKey, error) {
	if !s.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	rawBytes, err := wire.DecodeKeyHeader(encoded, pqc.KeyKindAuthVK, s.prof.Spec.ID)
	if err != nil {
		return nil, err
	}
	if len(rawBytes) != s.prof.Spec.SigPKSize {
		return nil, pqc.ErrInvalidKey
	}
	raw, err := s.sig.newPublicKey(rawBytes)
	if err != nil {
		return nil, err
	}
	return newVerifyKey(s, raw)
}

// SigningKey is a sender private signing key (KeyKindAuthSK = 0x5) with concurrent-safe Destroy.
type SigningKey struct {
	mu sync.RWMutex
	// +checklocks:mu
	destroyed bool
	suite     Suite
	// +checklocks:mu
	raw crypto.Signer
	vk  *VerifyKey
}

// GenerateSigningKey generates a fresh sender signing keypair for suite s.
func (s Suite) GenerateSigningKey() (*SigningKey, error) {
	if !s.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	raw, err := s.sig.generateKey()
	if err != nil {
		return nil, err
	}
	if raw == nil {
		return nil, pqc.ErrInvalidKey
	}
	vk, err := newVerifyKey(s, raw.Public())
	if err != nil {
		if s.sig.destroyPrivateKey != nil {
			s.sig.destroyPrivateKey(raw)
		}
		return nil, err
	}
	return &SigningKey{suite: s, raw: raw, vk: vk}, nil
}

// UnmarshalSigningKey parses a v3 KeyHeader-tagged sender signing seed for suite s.
func (s Suite) UnmarshalSigningKey(encoded []byte) (*SigningKey, error) {
	if !s.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	rawBytes, err := wire.DecodeKeyHeader(encoded, pqc.KeyKindAuthSK, s.prof.Spec.ID)
	if err != nil {
		return nil, err
	}
	if len(rawBytes) != s.prof.Spec.SigSKSize {
		return nil, pqc.ErrInvalidKey
	}
	raw, err := s.sig.newPrivateKey(rawBytes)
	if err != nil {
		return nil, err
	}
	if raw == nil {
		return nil, pqc.ErrInvalidKey
	}
	vk, err := newVerifyKey(s, raw.Public())
	if err != nil {
		if s.sig.destroyPrivateKey != nil {
			s.sig.destroyPrivateKey(raw)
		}
		return nil, err
	}
	return &SigningKey{suite: s, raw: raw, vk: vk}, nil
}

// Suite returns the Suite bound to sk.
func (sk *SigningKey) Suite() Suite {
	if sk == nil {
		return Suite{}
	}
	return sk.suite
}

// SuiteID returns the SuiteID bound to sk.
func (sk *SigningKey) SuiteID() pqc.SuiteID {
	if sk == nil {
		return 0
	}
	return sk.suite.prof.Spec.ID
}

// Security returns the security metadata for sk's suite, or a zero value if sk is nil or invalid.
func (sk *SigningKey) Security() pqc.Security {
	if sk == nil {
		return pqc.Security{}
	}
	return sk.suite.Security()
}

// VerifyKey returns the immutable public VerifyKey corresponding to sk.
func (sk *SigningKey) VerifyKey() *VerifyKey {
	if sk == nil {
		return nil
	}
	return sk.vk
}

// MarshalBinary encodes sk's seed in v3 KeyHeader-tagged binary format (KeyKindAuthSK = 0x5).
func (sk *SigningKey) MarshalBinary() ([]byte, error) {
	return sk.AppendBinary(nil)
}

// AppendBinary appends the v3 KeyHeader-tagged binary encoding of sk's seed to dst.
func (sk *SigningKey) AppendBinary(dst []byte) ([]byte, error) {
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
	rawBytes, err := sk.suite.sig.privateKeyBytes(sk.raw)
	if err != nil {
		return nil, err
	}
	defer subtleext.ClearBytes(rawBytes)
	return appendKeyHeader(dst, pqc.KeyKindAuthSK, sk.suite.prof.Spec.ID, rawBytes), nil
}

// Destroy wipes private signing key material from sk. Repeated calls are idempotent.
func (sk *SigningKey) Destroy() {
	if sk == nil {
		return
	}
	sk.mu.Lock()
	defer sk.mu.Unlock()
	if sk.destroyed {
		return
	}
	if sk.raw != nil && sk.suite.sig.destroyPrivateKey != nil {
		sk.suite.sig.destroyPrivateKey(sk.raw) // zeroize:callback-destroy
	}
	sk.raw = nil
	sk.destroyed = true
}

// Equal reports whether x is a SigningKey with the same SuiteID and secret material.
func (sk *SigningKey) Equal(x crypto.PrivateKey) bool {
	other, ok := x.(*SigningKey)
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
	a, err := sk.MarshalBinary()
	if err != nil {
		return false
	}
	defer subtleext.ClearBytes(a)
	b, err := other.MarshalBinary()
	if err != nil {
		return false
	}
	defer subtleext.ClearBytes(b)
	return subtle.ConstantTimeCompare(a, b) == 1
}

func (sk *SigningKey) checkAlive() error {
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

func (sk *SigningKey) signWithContext(ctxStr string, digest []byte) ([]byte, error) {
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
	return sk.suite.sig.sign(sk.raw, digest, &pqc.SignOptions{Context: ctxStr})
}

// RecipientPublicKey is an immutable recipient KEM public key (KeyKindAuthRecipPK = 0x6),
// cryptographically domain-separated from sealbox keys.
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

// Security returns the security metadata for pk's suite, or a zero value if pk is nil or invalid.
func (pk *RecipientPublicKey) Security() pqc.Security {
	if pk == nil {
		return pqc.Security{}
	}
	return pk.suite.Security()
}

// MarshalBinary encodes pk in v3 KeyHeader-tagged binary format (KeyKindAuthRecipPK = 0x6).
func (pk *RecipientPublicKey) MarshalBinary() ([]byte, error) {
	return pk.AppendBinary(nil)
}

// AppendBinary appends the v3 KeyHeader-tagged binary encoding of pk to dst.
func (pk *RecipientPublicKey) AppendBinary(dst []byte) ([]byte, error) {
	if pk == nil || !pk.suite.valid() || pk.raw == nil {
		return nil, pqc.ErrInvalidKey
	}
	return appendKeyHeader(dst, pqc.KeyKindAuthRecipPK, pk.suite.prof.Spec.ID, pk.raw.Raw), nil
}

// Equal reports whether x is a RecipientPublicKey with the same SuiteID and bytes.
func (pk *RecipientPublicKey) Equal(x crypto.PublicKey) bool {
	other, ok := x.(*RecipientPublicKey)
	if !ok || pk == nil || other == nil || pk.raw == nil || other.raw == nil {
		return false
	}
	return pk.suite.prof.Spec.ID == other.suite.prof.Spec.ID && pk.raw.Equal(other.raw)
}

// UnmarshalRecipientPublicKey parses a v3 KeyHeader-tagged RecipientPublicKey for suite s.
func (s Suite) UnmarshalRecipientPublicKey(encoded []byte) (*RecipientPublicKey, error) {
	if !s.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	rawBytes, err := wire.DecodeKeyHeader(encoded, pqc.KeyKindAuthRecipPK, s.prof.Spec.ID)
	if err != nil {
		return nil, err
	}
	raw, err := cascade.ParsePublicKey(s.prof, rawBytes)
	if err != nil {
		return nil, err
	}
	return &RecipientPublicKey{suite: s, raw: raw}, nil
}

// RecipientPrivateKey is a recipient KEM private key (KeyKindAuthRecipSK = 0x7) with concurrent-safe Destroy.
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
func (s Suite) GenerateRecipientKey() (*RecipientPrivateKey, error) {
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

// UnmarshalRecipientPrivateKey parses a 34-byte v3 KeyHeader-tagged RecipientPrivateKey for suite s.
func (s Suite) UnmarshalRecipientPrivateKey(encoded []byte) (*RecipientPrivateKey, error) {
	if !s.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	rawBytes, err := wire.DecodeKeyHeader(encoded, pqc.KeyKindAuthRecipSK, s.prof.Spec.ID)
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

// Security returns the security metadata for sk's suite, or a zero value if sk is nil or invalid.
func (sk *RecipientPrivateKey) Security() pqc.Security {
	if sk == nil {
		return pqc.Security{}
	}
	return sk.suite.Security()
}

// PublicKey returns the immutable RecipientPublicKey corresponding to sk.
func (sk *RecipientPrivateKey) PublicKey() *RecipientPublicKey {
	if sk == nil {
		return nil
	}
	return sk.pub
}

// MarshalBinary encodes sk in 34-byte v3 KeyHeader master-seed format (KeyKindAuthRecipSK = 0x7).
func (sk *RecipientPrivateKey) MarshalBinary() ([]byte, error) {
	return sk.AppendBinary(nil)
}

// AppendBinary appends the 34-byte v3 KeyHeader master-seed encoding of sk to dst.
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
	return appendKeyHeader(dst, pqc.KeyKindAuthRecipSK, sk.suite.prof.Spec.ID, seed[:]), nil
}

// Destroy wipes private KEM key material from sk. Repeated calls are idempotent.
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

// Equal reports whether x is a RecipientPrivateKey with the same SuiteID and secret material.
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
	seedA, okA := sk.snapshotSeed()
	seedB, okB := other.snapshotSeed()
	eq := okA && okB && subtleext.Equal32(&seedA, &seedB) == 1
	subtleext.Clear32(&seedA)
	subtleext.Clear32(&seedB)
	return eq
}

func (sk *RecipientPrivateKey) snapshotSeed() ([32]byte, bool) {
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed || sk.raw == nil {
		return [32]byte{}, false
	}
	seed, err := sk.raw.MasterSeed()
	return seed, err == nil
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

func appendKeyHeader(dst []byte, kind pqc.KeyKind, suiteID pqc.SuiteID, raw []byte) []byte {
	hdr := wire.EncodeKeyHeader(wire.KeyHeader{
		Version: pqc.WireVersion,
		KeyKind: kind,
		SuiteID: suiteID,
	})
	dst = append(dst, hdr[:]...)
	return append(dst, raw...)
}
