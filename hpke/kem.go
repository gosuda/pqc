package hpke

import (
	"crypto"
	"crypto/fips140"
	stdhpke "crypto/hpke"
	"crypto/subtle"
	"sync"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/secretmem"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/kem/hybrid/mlkemecdh"
	"gosuda.org/pqc/kem/hybrid/xwing"
	"gosuda.org/pqc/kem/mlkem"
)

// KEMDesc describes a pluggable KEM implementation for private-use HPKE KEM IDs (0xFF00..0xFFFF).
type KEMDesc struct {
	ID                uint16
	Name              string
	Security          pqc.Security
	PublicKeySize     int
	PrivateKeySize    int
	EncSize           int
	SharedSecretSize  int
	GenerateKey       func() (crypto.Decapsulator, error)
	NewPublicKey      func(b []byte) (crypto.Encapsulator, error)
	NewPrivateKey     func(b []byte) (crypto.Decapsulator, error)
	PrivateKeyBytes   func(sk crypto.Decapsulator) ([]byte, error)
	DestroyPrivateKey func(sk crypto.Decapsulator)
}

// KEM represents a Key Encapsulation Mechanism bound to an HPKE KEM ID.
type KEM struct {
	desc KEMDesc
}

// NewPrivateKEM registers a private-use HPKE KEM (ID must be in 0xFF00..0xFFFF).
func NewPrivateKEM(desc KEMDesc) (KEM, error) {
	idOK, descOK := validateHPKEKEMDescCore(hpkeKEMDescCheck{
		ID:                 desc.ID,
		NameLen:            len(desc.Name),
		PublicKeySize:      desc.PublicKeySize,
		PrivateKeySize:     desc.PrivateKeySize,
		EncSize:            desc.EncSize,
		SharedSecretSize:   desc.SharedSecretSize,
		HasPrivateKeyBytes: desc.PrivateKeyBytes != nil,
		HasCallbacks:       desc.GenerateKey != nil && desc.NewPublicKey != nil && desc.NewPrivateKey != nil,
	})
	if !idOK {
		return KEM{}, pqc.ErrUnsupportedSuite
	}
	if !descOK {
		return KEM{}, pqc.ErrInvalidInput
	}
	return KEM{desc: desc}, nil
}

// NewKEM returns a built-in Tier 1 HPKE KEM by RFC 9180bis / draft-ietf-hpke-pq ID.
func NewKEM(id uint16) (KEM, error) {
	switch id {
	case pqc.KEMIDMLKEM512:
		return MLKEM512(), nil
	case pqc.KEMIDMLKEM768:
		return MLKEM768(), nil
	case pqc.KEMIDMLKEM1024:
		return MLKEM1024(), nil
	case pqc.KEMIDMLKEM768P256:
		return MLKEM768P256(), nil
	case pqc.KEMIDMLKEM1024P384:
		return MLKEM1024P384(), nil
	case pqc.KEMIDXWing:
		return XWing(), nil
	default:
		return KEM{}, pqc.ErrUnsupportedSuite
	}
}

// MLKEM512 returns the draft-ietf-hpke-pq ML-KEM-512 KEM (0x0040).
func MLKEM512() KEM { return mlkemKEM(pqc.KEMIDMLKEM512, mlkem.MLKEM512()) }

// MLKEM768 returns the draft-ietf-hpke-pq ML-KEM-768 KEM (0x0041).
func MLKEM768() KEM { return mlkemKEM(pqc.KEMIDMLKEM768, mlkem.MLKEM768()) }

// MLKEM1024 returns the draft-ietf-hpke-pq ML-KEM-1024 KEM (0x0042).
func MLKEM1024() KEM { return mlkemKEM(pqc.KEMIDMLKEM1024, mlkem.MLKEM1024()) }

// MLKEM768P256 returns the draft-ietf-hpke-pq MLKEM768-P256 KEM (0x0050).
func MLKEM768P256() KEM { return mlkemECDH(pqc.KEMIDMLKEM768P256, mlkemecdh.MLKEM768P256()) }

// MLKEM1024P384 returns the draft-ietf-hpke-pq MLKEM1024-P384 KEM (0x0051).
func MLKEM1024P384() KEM { return mlkemECDH(pqc.KEMIDMLKEM1024P384, mlkemecdh.MLKEM1024P384()) }

type seedGetter interface {
	Seed() ([]byte, error)
}

type destroyer interface {
	Destroy()
}

func extractDecapBytes(sk crypto.Decapsulator) ([]byte, error) {
	if s, ok := sk.(seedGetter); ok {
		return s.Seed()
	}
	return nil, pqc.ErrInvalidKey
}

func destroyDecapKey(sk crypto.Decapsulator) {
	if k, ok := sk.(destroyer); ok {
		k.Destroy()
	}
}

// XWing returns the draft-ietf-hpke-pq X-Wing (MLKEM768-X25519) KEM (0x647A).
func XWing() KEM {
	return KEM{desc: KEMDesc{
		ID:                pqc.KEMIDXWing,
		Name:              "X-Wing",
		Security:          xwing.Security(),
		PublicKeySize:     xwing.PublicKeySize,
		PrivateKeySize:    xwing.SeedSize,
		EncSize:           xwing.CiphertextSize,
		SharedSecretSize:  xwing.SharedKeySize,
		GenerateKey:       func() (crypto.Decapsulator, error) { return xwing.GenerateKey() },
		NewPublicKey:      func(b []byte) (crypto.Encapsulator, error) { return xwing.NewPublicKey(b) },
		NewPrivateKey:     func(b []byte) (crypto.Decapsulator, error) { return xwing.NewPrivateKey(b) },
		PrivateKeyBytes:   extractDecapBytes,
		DestroyPrivateKey: destroyDecapKey,
	}}
}

// MLKEM768X25519 is an alias for XWing matching Go stdlib crypto/hpke naming.
func MLKEM768X25519() KEM { return XWing() }

func mlkemKEM(id uint16, p mlkem.Parameters) KEM {
	return KEM{desc: KEMDesc{
		ID:                id,
		Name:              p.String(),
		Security:          p.Security(),
		PublicKeySize:     p.PublicKeySize(),
		PrivateKeySize:    mlkem.SeedSize,
		EncSize:           p.CiphertextSize(),
		SharedSecretSize:  mlkem.SharedKeySize,
		GenerateKey:       func() (crypto.Decapsulator, error) { return mlkem.GenerateKey(p) },
		NewPublicKey:      func(b []byte) (crypto.Encapsulator, error) { return mlkem.NewPublicKey(p, b) },
		NewPrivateKey:     func(b []byte) (crypto.Decapsulator, error) { return mlkem.NewPrivateKey(p, b) },
		PrivateKeyBytes:   extractDecapBytes,
		DestroyPrivateKey: destroyDecapKey,
	}}
}

func mlkemECDH(id uint16, p mlkemecdh.Parameters) KEM {
	return KEM{desc: KEMDesc{
		ID:                id,
		Name:              p.String(),
		Security:          p.Security(),
		PublicKeySize:     p.PublicKeySize(),
		PrivateKeySize:    mlkemecdh.SeedSize,
		EncSize:           p.CiphertextSize(),
		SharedSecretSize:  mlkemecdh.SharedKeySize,
		GenerateKey:       func() (crypto.Decapsulator, error) { return mlkemecdh.GenerateKey(p) },
		NewPublicKey:      func(b []byte) (crypto.Encapsulator, error) { return mlkemecdh.NewPublicKey(p, b) },
		NewPrivateKey:     func(b []byte) (crypto.Decapsulator, error) { return mlkemecdh.NewPrivateKey(p, b) },
		PrivateKeyBytes:   extractDecapBytes,
		DestroyPrivateKey: destroyDecapKey,
	}}
}

func (k KEM) valid() bool {
	return validHPKEKEMIDCore(k.desc.ID) && k.desc.GenerateKey != nil && k.desc.NewPublicKey != nil && k.desc.NewPrivateKey != nil
}

// ID returns the 16-bit HPKE KEM identifier.
func (k KEM) ID() uint16 { return k.desc.ID }

// Name returns the canonical KEM name, or "hpke-invalid" for zero/invalid KEMs.
func (k KEM) Name() string {
	if !k.valid() {
		return "hpke-invalid"
	}
	return k.desc.Name
}

// Security returns the security metadata for k, or a zero value for invalid KEMs.
func (k KEM) Security() pqc.Security {
	if !k.valid() {
		return pqc.Security{}
	}
	return k.desc.Security
}

// PublicKeySize returns the encoded public key size in bytes.
func (k KEM) PublicKeySize() int { return k.desc.PublicKeySize }

// PrivateKeySize returns the encoded private key size in bytes.
func (k KEM) PrivateKeySize() int { return k.desc.PrivateKeySize }

// EncSize returns the encapsulated key (ciphertext) size in bytes.
func (k KEM) EncSize() int { return k.desc.EncSize }

// SharedSecretSize returns the KEM shared secret size in bytes.
func (k KEM) SharedSecretSize() int { return k.desc.SharedSecretSize }

// GenerateKey generates a fresh HPKE recipient private key for k.
func (k KEM) GenerateKey() (*PrivateKey, error) {
	if !k.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	dec, err := k.desc.GenerateKey()
	if err != nil {
		return nil, err
	}
	return wrapPrivateKey(k, dec)
}

// DeriveKeyPair deterministically derives an HPKE recipient keypair from ikm
// matching draft-ietf-hpke-pq and Go 1.27 crypto/hpke.
func (k KEM) DeriveKeyPair(ikm []byte) (*PrivateKey, error) {
	if !k.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	if k.desc.ID == pqc.KEMIDXWing && fips140.Enforced() {
		return nil, pqc.ErrUnsupportedSuite
	}
	if k.desc.PrivateKeySize <= 0 || len(ikm) < k.desc.PrivateKeySize {
		return nil, pqc.ErrInvalidInput
	}
	l16, err := toUint16Len(k.desc.PrivateKeySize)
	if err != nil {
		return nil, err
	}
	var suiteID [hpkeCoreKEMSuiteIDLen]byte
	encodeHPKEKEMSuiteIDCore(&suiteID, k.desc.ID)
	op := kdfOp{
		ver:    stdVersionLabel,
		sid:    suiteID[:],
		ikm:    ikm,
		label:  "DeriveKeyPair",
		length: l16,
	}
	var dk []byte
	if fips140.Enabled() {
		dk, err = SHAKE256().labeledDerive(op)
	} else {
		secretmem.Do(func() {
			dk, err = SHAKE256().labeledDerive(op)
		})
	}
	if err != nil {
		return nil, err
	}
	defer subtleext.ClearBytes(dk)
	return k.NewPrivateKey(dk)
}

// NewPublicKey parses an encoded public key for k.
func (k KEM) NewPublicKey(b []byte) (*PublicKey, error) {
	if !k.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	if k.desc.ID == pqc.KEMIDXWing && fips140.Enforced() {
		return nil, pqc.ErrUnsupportedSuite
	}
	if len(b) != k.desc.PublicKeySize {
		return nil, pqc.ErrInvalidKey
	}
	enc, err := k.desc.NewPublicKey(b)
	if err != nil {
		return nil, err
	}
	if enc == nil {
		return nil, pqc.ErrInvalidKey
	}
	return &PublicKey{kem: k, enc: enc}, nil
}

// NewPrivateKey parses an encoded private key for k.
func (k KEM) NewPrivateKey(b []byte) (*PrivateKey, error) {
	if !k.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	dec, err := k.desc.NewPrivateKey(b)
	if err != nil {
		return nil, err
	}
	return wrapPrivateKey(k, dec)
}

// FromStdlibPublicKey converts a supported Go stdlib crypto/hpke.PublicKey into an hpke.PublicKey.
func FromStdlibPublicKey(pk stdhpke.PublicKey) (*PublicKey, error) {
	if pk == nil {
		return nil, pqc.ErrInvalidKey
	}
	stdKEM := pk.KEM()
	if stdKEM == nil {
		return nil, pqc.ErrInvalidKey
	}
	k, err := NewKEM(stdKEM.ID())
	if err != nil {
		return nil, err
	}
	return k.NewPublicKey(pk.Bytes())
}

// FromStdlibPrivateKey converts a supported Go stdlib crypto/hpke.PrivateKey into an hpke.PrivateKey.
func FromStdlibPrivateKey(sk stdhpke.PrivateKey) (*PrivateKey, error) {
	if sk == nil {
		return nil, pqc.ErrInvalidKey
	}
	stdKEM := sk.KEM()
	if stdKEM == nil {
		return nil, pqc.ErrInvalidKey
	}
	k, err := NewKEM(stdKEM.ID())
	if err != nil {
		return nil, err
	}
	raw, err := sk.Bytes()
	if err != nil {
		return nil, pqc.ErrInvalidKey
	}
	defer subtleext.ClearBytes(raw)
	return k.NewPrivateKey(raw)
}

func wrapPrivateKey(k KEM, dec crypto.Decapsulator) (*PrivateKey, error) {
	if dec == nil {
		return nil, pqc.ErrInvalidKey
	}
	enc := dec.Encapsulator()
	if enc == nil {
		if k.desc.DestroyPrivateKey != nil {
			k.desc.DestroyPrivateKey(dec)
		}
		return nil, pqc.ErrInvalidKey
	}
	return &PrivateKey{kem: k, dec: dec, pub: &PublicKey{kem: k, enc: enc}}, nil
}

// PublicKey is an immutable HPKE KEM public key.
type PublicKey struct {
	kem KEM
	enc crypto.Encapsulator
}

func (pk *PublicKey) valid() bool {
	return pk != nil && pk.kem.valid() && pk.enc != nil
}

// KEM returns the KEM algorithm associated with pk.
func (pk *PublicKey) KEM() KEM {
	if pk == nil {
		return KEM{}
	}
	return pk.kem
}

// Bytes returns a fresh copy of the encoded public key bytes.
func (pk *PublicKey) Bytes() []byte {
	if !pk.valid() {
		return nil
	}
	return pk.enc.Bytes()
}

// Encapsulator returns the underlying crypto.Encapsulator.
func (pk *PublicKey) Encapsulator() crypto.Encapsulator {
	if !pk.valid() {
		return nil
	}
	return pk.enc
}

// Equal reports whether x is an hpke.PublicKey with the same KEM ID and bytes.
func (pk *PublicKey) Equal(x crypto.PublicKey) bool {
	other, ok := x.(*PublicKey)
	if !ok || !pk.valid() || !other.valid() || pk.kem.desc.ID != other.kem.desc.ID {
		return false
	}
	return subtle.ConstantTimeCompare(pk.Bytes(), other.Bytes()) == 1
}

// ToStdlibHPKEKey converts a supported Tier 1 public key to Go stdlib crypto/hpke.PublicKey.
func (pk *PublicKey) ToStdlibHPKEKey() (stdhpke.PublicKey, error) {
	if !pk.valid() {
		return nil, pqc.ErrInvalidKey
	}
	stdKEM, ok := stdlibKEM(pk.kem.desc.ID)
	if !ok || stdKEM == nil {
		return nil, pqc.ErrUnsupportedSuite
	}
	return stdKEM.NewPublicKey(pk.Bytes())
}

func (pk *PublicKey) encapsulate() (ss, ct []byte, err error) {
	if !pk.valid() {
		return nil, nil, pqc.ErrInvalidKey
	}
	ss, ct = pk.enc.Encapsulate()
	if len(ss) != pk.kem.desc.SharedSecretSize || len(ct) != pk.kem.desc.EncSize {
		subtleext.ClearBytes(ss)
		return nil, nil, pqc.ErrInvalidKey
	}
	return ss, ct, nil
}

// PrivateKey is an HPKE KEM recipient private key with concurrent-safe Destroy().
type PrivateKey struct {
	mu sync.RWMutex
	// +checklocks:mu
	destroyed bool
	kem       KEM
	// +checklocks:mu
	dec crypto.Decapsulator
	pub *PublicKey
}

// KEM returns the KEM algorithm associated with sk.
func (sk *PrivateKey) KEM() KEM {
	if sk == nil {
		return KEM{}
	}
	return sk.kem
}

// PublicKey returns the immutable public key corresponding to sk.
func (sk *PrivateKey) PublicKey() *PublicKey {
	if sk == nil {
		return nil
	}
	return sk.pub
}

// Bytes returns a fresh copy of the private key bytes, or ErrKeyDestroyed if wiped.
func (sk *PrivateKey) Bytes() ([]byte, error) {
	if sk == nil {
		return nil, pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed {
		return nil, pqc.ErrKeyDestroyed
	}
	if sk.dec == nil {
		return nil, pqc.ErrInvalidKey
	}
	if sk.kem.desc.PrivateKeyBytes == nil {
		return nil, pqc.ErrUnsupportedSuite
	}
	return sk.kem.desc.PrivateKeyBytes(sk.dec)
}

// BytesTo copies the encoded private key bytes into dst.
func (sk *PrivateKey) BytesTo(dst []byte) error {
	raw, err := sk.Bytes()
	if err != nil {
		return err
	}
	defer subtleext.ClearBytes(raw)
	if len(dst) != len(raw) {
		return pqc.ErrShortBuffer
	}
	copy(dst, raw)
	return nil
}

// ToStdlibHPKEKey converts a supported Tier 1 private key to Go stdlib crypto/hpke.PrivateKey.
func (sk *PrivateKey) ToStdlibHPKEKey() (stdhpke.PrivateKey, error) {
	if err := sk.checkAlive(); err != nil {
		return nil, err
	}
	stdKEM, ok := stdlibKEM(sk.kem.desc.ID)
	if !ok || stdKEM == nil {
		return nil, pqc.ErrUnsupportedSuite
	}
	raw, err := sk.Bytes()
	if err != nil {
		return nil, err
	}
	defer subtleext.ClearBytes(raw)
	return stdKEM.NewPrivateKey(raw)
}

func (sk *PrivateKey) checkAlive() error {
	if sk == nil {
		return pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed {
		return pqc.ErrKeyDestroyed
	}
	if !sk.kem.valid() || sk.dec == nil {
		return pqc.ErrInvalidKey
	}
	return nil
}

func (sk *PrivateKey) decapsulate(enc []byte) ([]byte, error) {
	if sk == nil {
		return nil, pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed {
		return nil, pqc.ErrKeyDestroyed
	}
	if sk.dec == nil {
		return nil, pqc.ErrInvalidKey
	}
	if len(enc) != sk.kem.desc.EncSize {
		return nil, pqc.ErrInvalidCiphertext
	}
	ss, err := sk.dec.Decapsulate(enc)
	if err != nil {
		return nil, err
	}
	if len(ss) != sk.kem.desc.SharedSecretSize {
		subtleext.ClearBytes(ss)
		return nil, pqc.ErrInvalidCiphertext
	}
	return ss, nil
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
	if sk.dec != nil {
		if sk.kem.desc.DestroyPrivateKey != nil {
			sk.kem.desc.DestroyPrivateKey(sk.dec) // zeroize:callback-destroy
		} else {
			destroyDecapKey(sk.dec)
		}
	}
	sk.dec = nil
	sk.destroyed = true
}

// Equal reports whether x is an hpke.PrivateKey with the same KEM ID and secret material.
func (sk *PrivateKey) Equal(x crypto.PrivateKey) bool {
	other, ok := x.(*PrivateKey)
	if !ok || sk == nil || other == nil {
		return false
	}
	if sk == other {
		sk.mu.RLock()
		alive := !sk.destroyed && sk.dec != nil
		sk.mu.RUnlock()
		return alive
	}
	if sk.kem.desc.ID != other.kem.desc.ID {
		return false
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
