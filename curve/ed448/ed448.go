package ed448

import (
	"crypto"
	"crypto/rand"
	"crypto/subtle"
	"io"
	"sync"

	"gosuda.org/pqc"
	internaled448 "gosuda.org/pqc/internal/ed448"
	"gosuda.org/pqc/internal/keccak"
	"gosuda.org/pqc/internal/secretmem"
	"gosuda.org/pqc/internal/subtleext"
)

const (
	// SeedSize is the length in bytes of an Ed448 private key seed.
	SeedSize = internaled448.SeedSize
	// PublicKeySize is the length in bytes of an Ed448 public key.
	PublicKeySize = internaled448.PublicKeySize
	// SignatureSize is the length in bytes of an Ed448 signature.
	SignatureSize = internaled448.SignatureSize
	// ContextMaxSize is the maximum byte length of an RFC 8032 context string.
	ContextMaxSize = 255
)

var (
	_ crypto.Signer        = (*PrivateKey)(nil)
	_ crypto.MessageSigner = (*PrivateKey)(nil)
	_ crypto.PrivateKey    = (*PrivateKey)(nil)
	_ crypto.PublicKey     = (*PublicKey)(nil)
	_ interface {
		Public() crypto.PublicKey
		Equal(crypto.PrivateKey) bool
	} = (*PrivateKey)(nil)
	_ interface {
		Equal(crypto.PublicKey) bool
	} = (*PublicKey)(nil)
)

// Security returns the security metadata for RFC 8032 Ed448 signatures.
func Security() pqc.Security {
	return pqc.Security{
		Category:      pqc.CategoryNone,
		IND:           pqc.INDNone,
		Reject:        pqc.RejectExplicit,
		ClassicalBits: 224,
		ConstantTime:  true,
		FIPS:          pqc.FIPSNone,
		Status:        pqc.StatusFinal,
		Assumptions:   pqc.AssumptionECC,
		Attrs:         pqc.AttrEUFCMA | pqc.AttrSUFCMA,
	}
}

// Options configures RFC 8032 Ed448 and Ed448ph signing and verification.
// It implements crypto.SignerOpts.
type Options struct {
	// Hash specifies the hash function for crypto.SignerOpts compatibility.
	// It must be crypto.Hash(0) for both pure Ed448 and Ed448ph (which computes
	// SHAKE256(message, 64) internally when PreHash is true).
	Hash crypto.Hash

	// PreHash enables RFC 8032 Ed448ph mode (dom4 phflag=1, PH(M) = SHAKE256(M, 64)).
	// When false, pure Ed448 mode (dom4 phflag=0) is used.
	PreHash bool

	// Context is the optional RFC 8032 domain-separation context string (0..255 bytes).
	Context string
}

// HashFunc implements crypto.SignerOpts and returns o.Hash, or 0 if o is nil.
func (o *Options) HashFunc() crypto.Hash {
	if o == nil {
		return 0
	}
	return o.Hash
}

type resolvedOpts struct {
	preHash bool
	ctx     string
}

func validateOptions(o *Options) (resolvedOpts, error) {
	if o == nil {
		return resolvedOpts{}, nil
	}
	if o.Hash != 0 {
		return resolvedOpts{}, pqc.ErrUnsupportedHash
	}
	if len(o.Context) > ContextMaxSize {
		return resolvedOpts{}, pqc.ErrContextTooLong
	}
	return resolvedOpts{preHash: o.PreHash, ctx: o.Context}, nil
}

func resolveSignerOpts(opts crypto.SignerOpts) (resolvedOpts, error) {
	switch o := opts.(type) {
	case nil:
		return resolvedOpts{}, nil
	case *Options:
		return validateOptions(o)
	case crypto.Hash:
		if o != 0 {
			return resolvedOpts{}, pqc.ErrUnsupportedHash
		}
		return resolvedOpts{}, nil
	default:
		if opts.HashFunc() != 0 {
			return resolvedOpts{}, pqc.ErrUnsupportedHash
		}
		return resolvedOpts{}, pqc.ErrInvalidInput
	}
}

// PublicKey is an immutable RFC 8032 Ed448 verification key.
type PublicKey struct {
	raw [PublicKeySize]byte
	ok  bool
}

// NewPublicKey parses and validates a 57-byte RFC 8032 Ed448 public key.
// Non-canonical encodings, off-curve points, and 4-torsion small-order points are rejected.
func NewPublicKey(encoding []byte) (*PublicKey, error) {
	if len(encoding) != PublicKeySize {
		return nil, pqc.ErrInvalidKey
	}
	var raw [PublicKeySize]byte
	copy(raw[:], encoding)
	if !internaled448.ValidatePublicKey(&raw) {
		return nil, pqc.ErrInvalidKey
	}
	return &PublicKey{raw: raw, ok: true}, nil
}

// Bytes returns a fresh copy of the 57-byte Ed448 public key encoding, or nil if uninitialized.
func (pk *PublicKey) Bytes() []byte {
	if pk == nil || !pk.ok {
		return nil
	}
	out := make([]byte, PublicKeySize)
	copy(out, pk.raw[:])
	return out
}

// Equal reports whether pk and x represent the same Ed448 public key in constant time.
func (pk *PublicKey) Equal(x crypto.PublicKey) bool {
	other, ok := x.(*PublicKey)
	if !ok || pk == nil || other == nil || !pk.ok || !other.ok {
		return false
	}
	return subtle.ConstantTimeCompare(pk.raw[:], other.raw[:]) == 1
}

// Verify checks a pure RFC 8032 Ed448 signature over message with an empty context.
func (pk *PublicKey) Verify(message, sig []byte) bool {
	return pk.VerifyWithOptions(message, sig, nil) == nil
}

// VerifyWithOptions strictly verifies an RFC 8032 Ed448 or Ed448ph signature over message.
func (pk *PublicKey) VerifyWithOptions(message, sig []byte, opts *Options) error {
	if pk == nil || !pk.ok {
		return pqc.ErrInvalidKey
	}
	ro, err := validateOptions(opts)
	if err != nil {
		return err
	}
	if len(sig) != SignatureSize {
		return pqc.ErrInvalidSignature
	}
	var ctxBuf [ContextMaxSize]byte
	ctxLen := copy(ctxBuf[:], ro.ctx)
	var sigArr [SignatureSize]byte
	copy(sigArr[:], sig)
	pubRaw := pk.raw

	var ok bool
	if ro.preHash {
		var ph [64]byte
		keccak.SumSHAKE256(ph[:], message)
		ok = internaled448.VerifyPreHash(&pubRaw, &ph, ctxBuf[:ctxLen], &sigArr)
	} else {
		ok = internaled448.Verify(&pubRaw, message, ctxBuf[:ctxLen], &sigArr)
	}
	if !ok {
		return pqc.ErrInvalidSignature
	}
	return nil
}

// PrivateKey is a thread-safe RFC 8032 Ed448 signing key implementing
// crypto.Signer and crypto.MessageSigner.
type PrivateKey struct {
	mu sync.RWMutex
	// +checklocks:mu
	destroyed bool
	// +checklocks:mu
	raw [internaled448.PrivateKeySize]byte
	// +checklocks:mu
	pub *PublicKey // zeroize:public
}

// GenerateKey generates a fresh random RFC 8032 Ed448 private key.
func GenerateKey() (*PrivateKey, error) {
	var seed [SeedSize]byte
	_, _ = rand.Read(seed[:])
	sk, err := NewPrivateKey(seed[:])
	subtleext.ClearBytes(seed[:])
	return sk, err
}

// NewPrivateKey derives an RFC 8032 Ed448 private key from a 57-byte seed.
func NewPrivateKey(seed []byte) (*PrivateKey, error) {
	if len(seed) != SeedSize {
		return nil, pqc.ErrInvalidKey
	}
	var seedArr [SeedSize]byte
	var rawArr [internaled448.PrivateKeySize]byte
	copy(seedArr[:], seed)
	secretmem.Do(func() {
		internaled448.NewKeyFromSeed(&seedArr, &rawArr)
	})
	var pubRaw [PublicKeySize]byte
	copy(pubRaw[:], rawArr[SeedSize:])
	sk := &PrivateKey{
		raw: rawArr,
		pub: &PublicKey{raw: pubRaw, ok: true},
	}
	subtleext.ClearBytes(seedArr[:])
	subtleext.ClearBytes(rawArr[:])
	return sk, nil
}

// PublicKey returns the immutable verification key corresponding to sk, or nil if uninitialized.
func (sk *PrivateKey) PublicKey() *PublicKey {
	if sk == nil {
		return nil
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	return sk.pub
}

// Public implements crypto.Signer and returns the public key corresponding to sk,
// or untyped nil if sk is nil or uninitialized.
func (sk *PrivateKey) Public() crypto.PublicKey {
	pk := sk.PublicKey()
	if pk == nil {
		return nil
	}
	return pk
}

// Seed returns a fresh copy of the 57-byte private seed.
func (sk *PrivateKey) Seed() ([]byte, error) {
	out := make([]byte, SeedSize)
	if err := sk.SeedTo(out); err != nil {
		subtleext.ClearBytes(out)
		return nil, err
	}
	return out, nil
}

// SeedTo writes the 57-byte private seed into dst without allocating.
func (sk *PrivateKey) SeedTo(dst []byte) error {
	if sk == nil {
		return pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed {
		return pqc.ErrKeyDestroyed
	}
	if sk.pub == nil || !sk.pub.ok {
		return pqc.ErrInvalidKey
	}
	if len(dst) != SeedSize {
		return pqc.ErrShortBuffer
	}
	copy(dst, sk.raw[:SeedSize])
	return nil
}

// Sign implements crypto.Signer. Ed448 signatures are deterministic per RFC 8032,
// so the random reader is unused. Pass nil, crypto.Hash(0), or *Options.
func (sk *PrivateKey) Sign(_ io.Reader, message []byte, opts crypto.SignerOpts) ([]byte, error) {
	ro, err := resolveSignerOpts(opts)
	if err != nil {
		return nil, err
	}
	var ctxBuf [ContextMaxSize]byte
	ctxLen := copy(ctxBuf[:], ro.ctx)
	if ro.preHash {
		return sk.SignPreHash(message, ctxBuf[:ctxLen])
	}
	return sk.SignWithContext(message, ctxBuf[:ctxLen])
}

// SignMessage implements crypto.MessageSigner. Ed448 signatures are deterministic per RFC 8032,
// so the random reader is unused. Pass nil, crypto.Hash(0), or *Options.
func (sk *PrivateKey) SignMessage(_ io.Reader, message []byte, opts crypto.SignerOpts) ([]byte, error) {
	return sk.Sign(nil, message, opts)
}

// SignWithContext produces a pure RFC 8032 Ed448 signature over message with optional context (0..255 bytes).
func (sk *PrivateKey) SignWithContext(message, ctx []byte) ([]byte, error) {
	sig := make([]byte, SignatureSize)
	if err := sk.SignWithContextTo(sig, message, ctx); err != nil {
		subtleext.ClearBytes(sig)
		return nil, err
	}
	return sig, nil
}

// SignWithContextTo writes a pure RFC 8032 Ed448 signature over message into dst without allocating.
func (sk *PrivateKey) SignWithContextTo(dst, message, ctx []byte) error {
	return sk.signTo(dst, message, ctx, false)
}

// SignPreHash produces an RFC 8032 Ed448ph signature over message with optional context (0..255 bytes).
// It computes PH(message) = SHAKE256(message, 64) internally per RFC 8032 rather than accepting a precomputed digest.
func (sk *PrivateKey) SignPreHash(message, ctx []byte) ([]byte, error) {
	sig := make([]byte, SignatureSize)
	if err := sk.SignPreHashTo(sig, message, ctx); err != nil {
		subtleext.ClearBytes(sig)
		return nil, err
	}
	return sig, nil
}

// SignPreHashTo writes an RFC 8032 Ed448ph signature over message into dst without allocating.
// It computes PH(message) = SHAKE256(message, 64) internally per RFC 8032 rather than accepting a precomputed digest.
func (sk *PrivateKey) SignPreHashTo(dst, message, ctx []byte) error {
	return sk.signTo(dst, message, ctx, true)
}

func (sk *PrivateKey) signTo(dst, message, ctx []byte, preHash bool) error {
	if sk == nil {
		return pqc.ErrInvalidKey
	}
	if len(ctx) > ContextMaxSize {
		return pqc.ErrContextTooLong
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed {
		return pqc.ErrKeyDestroyed
	}
	if sk.pub == nil || !sk.pub.ok {
		return pqc.ErrInvalidKey
	}
	if len(dst) != SignatureSize {
		return pqc.ErrShortBuffer
	}
	skLocal := sk.raw
	var sigArr [SignatureSize]byte
	if preHash {
		var ph [64]byte
		keccak.SumSHAKE256(ph[:], message)
		secretmem.Do(func() {
			internaled448.SignPreHash(&skLocal, &ph, ctx, &sigArr)
		})
		subtleext.ClearBytes(ph[:])
	} else {
		secretmem.Do(func() {
			internaled448.Sign(&skLocal, message, ctx, &sigArr)
		})
	}
	subtleext.ClearBytes(skLocal[:])
	copy(dst, sigArr[:])
	return nil
}

// Equal reports whether sk and x represent the same Ed448 private key in constant time
// without lock-order deadlocks.
func (sk *PrivateKey) Equal(x crypto.PrivateKey) bool {
	other, ok := x.(*PrivateKey)
	if !ok || sk == nil || other == nil {
		return false
	}
	if sk == other {
		sk.mu.RLock()
		alive := !sk.destroyed && sk.pub != nil && sk.pub.ok
		sk.mu.RUnlock()
		return alive
	}
	var a, b [SeedSize]byte
	okA := sk.copySeedSnapshot(&a)
	okB := other.copySeedSnapshot(&b)
	eq := okA && okB && subtle.ConstantTimeCompare(a[:], b[:]) == 1
	subtleext.ClearBytes(a[:])
	subtleext.ClearBytes(b[:])
	return eq
}

func (sk *PrivateKey) copySeedSnapshot(dst *[SeedSize]byte) bool {
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed || sk.pub == nil || !sk.pub.ok {
		return false
	}
	copy(dst[:], sk.raw[:SeedSize])
	return true
}

// Destroy wipes the private key material in place and marks sk unusable.
// Repeated calls are idempotent.
func (sk *PrivateKey) Destroy() {
	if sk == nil {
		return
	}
	sk.mu.Lock()
	defer sk.mu.Unlock()
	if sk.destroyed || sk.pub == nil {
		return
	}
	subtleext.ClearBytes(sk.raw[:])
	sk.destroyed = true
}
