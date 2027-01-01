package ed448

import (
	"crypto"
	"crypto/rand"
	"crypto/subtle"
	"encoding/binary"
	"io"
	"sync"
	"sync/atomic"

	"gosuda.org/pqc"
	internaled448 "gosuda.org/pqc/internal/ed448"
	"gosuda.org/pqc/internal/entropy"
	"gosuda.org/pqc/internal/keccak"
	"gosuda.org/pqc/internal/policy"
	"gosuda.org/pqc/internal/secretmem"
	"gosuda.org/pqc/internal/signadapter"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/rng"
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
	_ crypto.PrivateKey = (*PrivateKey)(nil)
	_ crypto.PublicKey  = (*PublicKey)(nil)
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

// Options configures pure RFC 8032 Ed448 signing.
type Options struct {
	// Context is the optional RFC 8032 domain-separation context (0..255 bytes).
	Context string
}

// SignerOptions configures the Go standard signer adapter.
type SignerOptions struct {
	// Hash specifies the hash function for crypto.SignerOpts compatibility.
	// It must be crypto.Hash(0); Go does not assign SHAKE256 a crypto.Hash value.
	Hash crypto.Hash

	// PreHash enables RFC 8032 Ed448ph mode (dom4 phflag=1, PH(M) = SHAKE256(M, 64)).
	// The adapter's Sign expects the 64-byte SHAKE256 digest in this mode;
	// SignMessage instead computes the digest from the original message.
	PreHash bool

	// Context is the optional RFC 8032 domain-separation context string (0..255 bytes).
	Context string
}

// HashFunc implements crypto.SignerOpts and returns o.Hash, or 0 if o is nil.
func (o *SignerOptions) HashFunc() crypto.Hash {
	if o == nil {
		return 0
	}
	return o.Hash
}

type resolvedOpts struct {
	preHash bool
	ctx     string
}

func validateOptions(o *SignerOptions) (resolvedOpts, error) {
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
	case *SignerOptions:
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

// Support describes the default operation. An explicit provider is checked
// separately and is not accepted in strict mode.
func Support(op pqc.Operation) pqc.OperationSupport {
	switch op {
	case pqc.OpGenerateKey, pqc.OpImportSeed, pqc.OpImportPublicKey:
		return policy.Allow(pqc.BackendLocal)
	default:
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
}

// PublicKey is an immutable RFC 8032 Ed448 verification key.
type PublicKey struct {
	raw [PublicKeySize]byte
	ok  bool
}

// ImportPublicKey parses and validates a 57-byte RFC 8032 Ed448 public key.
// Non-canonical encodings, off-curve points, and 4-torsion small-order points are rejected.
func ImportPublicKey(encoding []byte) (*PublicKey, error) {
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

// ExportRaw returns a fresh copy of the 57-byte Ed448 public key encoding.
func (pk *PublicKey) ExportRaw() ([]byte, error) {
	if pk == nil || !pk.ok {
		return nil, pqc.ErrInvalidKey
	}
	raw := pk.raw
	return raw[:], nil
}

// Support reports the availability of verification or raw export on pk.
func (pk *PublicKey) Support(op pqc.Operation) pqc.OperationSupport {
	switch op {
	case pqc.OpVerify, pqc.OpExportRaw:
		if pk == nil || !pk.ok {
			return policy.Deny(pqc.ErrInvalidKey)
		}
		return policy.Allow(pqc.BackendLocal)
	default:
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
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
func (pk *PublicKey) Verify(message, sig []byte) error {
	return pk.VerifyContext(message, sig, "")
}

// VerifyContext checks a pure RFC 8032 Ed448 signature with the specified context.
func (pk *PublicKey) VerifyContext(message, sig []byte, ctx string) error {
	return pk.verify(message, sig, []byte(ctx), false)
}

// VerifyPreHash checks an RFC 8032 Ed448ph signature over the original message.
// It computes SHAKE256(message, 64) internally.
func (pk *PublicKey) VerifyPreHash(message, sig, ctx []byte) error {
	return pk.verify(message, sig, ctx, true)
}

func (pk *PublicKey) verify(message, sig, ctx []byte, preHash bool) error {
	if pk == nil || !pk.ok {
		return pqc.ErrInvalidKey
	}
	if len(ctx) > ContextMaxSize {
		return pqc.ErrContextTooLong
	}
	if len(sig) != SignatureSize {
		return pqc.ErrInvalidSignature
	}
	var ok bool
	if preHash {
		var ph [64]byte
		keccak.SumSHAKE256(ph[:], message)
		ok = internaled448.VerifyPreHash(&pk.raw, &ph, ctx, (*[SignatureSize]byte)(sig))
		subtleext.ClearBytes(ph[:])
	} else {
		ok = internaled448.Verify(&pk.raw, message, ctx, (*[SignatureSize]byte)(sig))
	}
	if !ok {
		return pqc.ErrInvalidSignature
	}
	return nil
}

// PrivateKey is an RFC 8032 Ed448 signing key safe for concurrent use. It must not be copied.
type PrivateKey struct {
	pub *PublicKey // immutable, zeroize:public

	words     [(SeedSize + 7) / 8]atomic.Uint64
	destroyed atomic.Bool
	destroyMu sync.Mutex
}

// GenerateKey generates a fresh random RFC 8032 Ed448 private key.
func GenerateKey() (*PrivateKey, error) {
	var seed [SeedSize]byte
	_, _ = rand.Read(seed[:])
	return importGeneratedSeed(&seed)
}

// GenerateKeyWithRNG generates a fresh Ed448 private key using provider.
func GenerateKeyWithRNG(provider rng.Provider) (*PrivateKey, error) {
	if s := Support(pqc.OpGenerateKey); !s.Allowed {
		return nil, s.Reason
	}
	var seed [SeedSize]byte
	if err := entropy.Fill(provider, seed[:]); err != nil {
		return nil, err
	}
	return importGeneratedSeed(&seed)
}

func importGeneratedSeed(seed *[SeedSize]byte) (*PrivateKey, error) {
	sk, err := ImportSeed(seed[:])
	subtleext.ClearBytes(seed[:])
	return sk, err
}

// ImportSeed derives an RFC 8032 Ed448 private key from a 57-byte seed.
func ImportSeed(seed []byte) (*PrivateKey, error) {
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
	sk := &PrivateKey{pub: &PublicKey{raw: pubRaw, ok: true}}
	for i := range SeedSize / 8 {
		sk.words[i].Store(binary.LittleEndian.Uint64(seedArr[8*i:]))
	}
	sk.words[SeedSize/8].Store(uint64(seedArr[SeedSize-1]))
	subtleext.ClearBytes(seedArr[:])
	subtleext.ClearBytes(rawArr[:])
	return sk, nil
}

// PublicKey returns the immutable verification key corresponding to sk, or nil if uninitialized.
func (sk *PrivateKey) PublicKey() *PublicKey {
	if sk == nil {
		return nil
	}
	return sk.pub
}

// Public returns the public key corresponding to sk,
// or untyped nil if sk is nil or uninitialized.
func (sk *PrivateKey) Public() crypto.PublicKey {
	pk := sk.PublicKey()
	if pk == nil {
		return nil
	}
	return pk
}

// ExportSeed returns a fresh copy of the 57-byte private seed.
func (sk *PrivateKey) ExportSeed() ([]byte, error) {
	out := make([]byte, SeedSize)
	if err := sk.copySeed(out); err != nil {
		return nil, err
	}
	return out, nil
}

// copySeed fills a private snapshot. No caller may publish dst on error.
func (sk *PrivateKey) copySeed(dst []byte) error {
	if err := sk.state(); err != nil {
		return err
	}
	for i := range SeedSize / 8 {
		binary.LittleEndian.PutUint64(dst[8*i:], sk.words[i].Load())
	}
	dst[SeedSize-1] = byte(sk.words[SeedSize/8].Load() & 0xff)
	if sk.destroyed.Load() {
		subtleext.ClearBytes(dst)
		return pqc.ErrKeyDestroyed
	}
	return nil
}

// Support reports the availability of signing or seed export on sk.
// OpSignDigest refers to AsSigner().Sign with the 64-byte Ed448ph digest.
// The direct SignPreHash method takes the original message.
func (sk *PrivateKey) Support(op pqc.Operation) pqc.OperationSupport {
	switch op {
	case pqc.OpSign, pqc.OpSignDeterministic, pqc.OpSignDigest, pqc.OpExportSeed:
		if err := sk.state(); err != nil {
			return policy.Deny(err)
		}
		return policy.Allow(pqc.BackendLocal)
	default:
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
}

func (sk *PrivateKey) state() error {
	if sk == nil || sk.pub == nil {
		return pqc.ErrInvalidKey
	}
	if sk.destroyed.Load() {
		return pqc.ErrKeyDestroyed
	}
	return nil
}

// AsSigner returns a standard signer borrowing sk. It accepts nil or
// crypto/rand.Reader and never draws random bytes. The adapter accepts nil,
// crypto.Hash(0), or *SignerOptions. Destroy also disables the adapter.
func (sk *PrivateKey) AsSigner() crypto.MessageSigner {
	return signadapter.New(sk.Public, sk.signAdapter, sk.signMessageAdapter)
}

func (sk *PrivateKey) signAdapter(_ io.Reader, input []byte, opts crypto.SignerOpts) ([]byte, error) {
	ro, err := resolveSignerOpts(opts)
	if err != nil {
		return nil, err
	}
	if !ro.preHash {
		return sk.SignWithOptions(input, Options{Context: ro.ctx})
	}
	if len(input) != 64 {
		return nil, pqc.ErrInvalidInput
	}
	return sk.sign(signInput{ctx: []byte(ro.ctx), digest: (*[64]byte)(input)})
}

func (sk *PrivateKey) signMessageAdapter(_ io.Reader, message []byte, opts crypto.SignerOpts) ([]byte, error) {
	ro, err := resolveSignerOpts(opts)
	if err != nil {
		return nil, err
	}
	if ro.preHash {
		return sk.SignPreHash(message, []byte(ro.ctx))
	}
	return sk.SignWithOptions(message, Options{Context: ro.ctx})
}

// Sign produces a deterministic pure Ed448 signature with an empty context.
func (sk *PrivateKey) Sign(message []byte) ([]byte, error) {
	return sk.SignWithOptions(message, Options{})
}

// SignWithOptions produces a deterministic pure Ed448 signature with the specified context.
func (sk *PrivateKey) SignWithOptions(message []byte, opts Options) ([]byte, error) {
	return sk.sign(signInput{message: message, ctx: []byte(opts.Context)})
}

// SignWithContextTo writes a pure RFC 8032 Ed448 signature into dst without allocating.
// Dst must have length SignatureSize and may overlap message or ctx.
func (sk *PrivateKey) SignWithContextTo(dst, message, ctx []byte) error {
	return sk.signTo(dst, signInput{message: message, ctx: ctx})
}

// SignPreHash produces an RFC 8032 Ed448ph signature over message with optional context (0..255 bytes).
// It computes PH(message) = SHAKE256(message, 64) internally per RFC 8032 rather than accepting a precomputed digest.
func (sk *PrivateKey) SignPreHash(message, ctx []byte) ([]byte, error) {
	return sk.sign(signInput{message: message, ctx: ctx, preHash: true})
}

// SignPreHashTo writes an RFC 8032 Ed448ph signature over message into dst without allocating.
// Like SignPreHash, it takes the original message. Dst must have length SignatureSize
// and may overlap message or ctx.
func (sk *PrivateKey) SignPreHashTo(dst, message, ctx []byte) error {
	return sk.signTo(dst, signInput{message: message, ctx: ctx, preHash: true})
}

type signInput struct {
	message, ctx []byte
	preHash      bool
	digest       *[64]byte
}

func (sk *PrivateKey) sign(input signInput) ([]byte, error) {
	sig := make([]byte, SignatureSize)
	if err := sk.signTo(sig, input); err != nil {
		return nil, err
	}
	return sig, nil
}

func (sk *PrivateKey) signTo(dst []byte, input signInput) error {
	if sk == nil {
		return pqc.ErrInvalidKey
	}
	if len(input.ctx) > ContextMaxSize {
		return pqc.ErrContextTooLong
	}
	if len(dst) != SignatureSize {
		if err := sk.state(); err != nil {
			return err
		}
		return pqc.ErrShortBuffer
	}
	var skLocal [internaled448.PrivateKeySize]byte
	if err := sk.copySeed(skLocal[:SeedSize]); err != nil {
		return err
	}
	copy(skLocal[SeedSize:], sk.pub.raw[:])
	// The core signer finishes reading the message and context before writing dst.
	sig := (*[SignatureSize]byte)(dst)
	var err error
	secretmem.Do(func() {
		switch {
		case input.digest != nil:
			err = internaled448.SignPreHash(&skLocal, input.digest, input.ctx, sig)
		case input.preHash:
			var ph [64]byte
			keccak.SumSHAKE256(ph[:], input.message)
			err = internaled448.SignPreHash(&skLocal, &ph, input.ctx, sig)
			subtleext.ClearBytes(ph[:])
		default:
			err = internaled448.Sign(&skLocal, input.message, input.ctx, sig)
		}
		subtleext.ClearBytes(skLocal[:])
	})
	return err
}

// Equal reports whether sk and x represent the same Ed448 private key in constant time.
func (sk *PrivateKey) Equal(x crypto.PrivateKey) bool {
	other, ok := x.(*PrivateKey)
	if !ok || sk == nil || other == nil {
		return false
	}
	if sk == other {
		return sk.state() == nil
	}
	var a, b [SeedSize]byte
	okA := sk.copySeed(a[:]) == nil
	okB := other.copySeed(b[:]) == nil
	eq := okA && okB && subtle.ConstantTimeCompare(a[:], b[:]) == 1
	subtleext.ClearBytes(a[:])
	subtleext.ClearBytes(b[:])
	return eq
}

// Destroy wipes the private key material in place and marks sk unusable.
// Repeated calls are idempotent.
func (sk *PrivateKey) Destroy() {
	if sk == nil || sk.pub == nil {
		return
	}
	sk.destroyMu.Lock()
	defer sk.destroyMu.Unlock()
	if sk.destroyed.CompareAndSwap(false, true) {
		subtleext.ClearAtomicU64(sk.words[:])
	}
}
