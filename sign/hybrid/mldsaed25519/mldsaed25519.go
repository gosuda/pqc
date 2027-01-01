package mldsaed25519

import (
	"crypto"
	"crypto/ed25519"
	"crypto/fips140"
	"crypto/rand"
	"crypto/sha3"
	"crypto/sha512"
	"crypto/subtle"
	"io"
	"sync"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/keccak"
	"gosuda.org/pqc/internal/secretmem"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/sign/mldsa"
)

const (
	// SeedSize is the 32-byte master root seed length.
	SeedSize = 32
	// PublicKeySize is ML-DSA-65 PK (1952B) || Ed25519 PK (32B) = 1984B.
	PublicKeySize = mldsa.MLDSA65PublicKeySize + ed25519.PublicKeySize
	// SignatureSize is ML-DSA-65 Sig (3309B) || Ed25519 Sig (64B) = 3373B.
	SignatureSize = mldsa.MLDSA65SignatureSize + ed25519.SignatureSize
)

func buildCompositeMessageRep(dst *[comp25519MPrimeMaxLen]byte, ctxStr string, msg []byte) []byte {
	cLen := len(ctxStr)
	if cLen > comp25519MaxCtxLen {
		return nil
	}
	var prefixBuf [comp25519PrefixLen]byte
	var lblBuf [comp25519LabelLen]byte
	var ctxBuf [comp25519MaxCtxLen]byte
	copy(prefixBuf[:], compositePrefix)
	copy(lblBuf[:], compositeLabel)
	copy(ctxBuf[:], ctxStr)
	digest := sha512.Sum512(msg)
	ctxEnd, ok := encodeComposite25519HeaderCore(dst, &prefixBuf, &lblBuf, ctxBuf[:cLen])
	if !ok {
		return nil
	}
	n, ok := appendComposite25519DigestCore(dst, ctxEnd, &digest)
	if !ok || n < 0 || n > len(dst) {
		return nil
	}
	return dst[:n]
}

func buildSigningMessageRep(dst *[comp25519MPrimeMaxLen]byte, ctxStr string, msg []byte) []byte {
	if fips140.Enabled() {
		return buildCompositeMessageRep(dst, ctxStr, msg)
	}
	var mPrime []byte
	secretmem.Do(func() {
		mPrime = buildCompositeMessageRep(dst, ctxStr, msg)
	})
	return mPrime
}

func resolveSignOptions(o *pqc.SignOptions) (string, error) {
	if o == nil {
		return "", nil
	}
	ph, err := o.Validate()
	if err != nil {
		return "", err
	}
	hashID := uint8(0)
	if o.Hash != 0 {
		hashID = 1
	}
	if !validateComposite25519OptionCore(len(o.Context), o.ExternalMu, uint8(ph), hashID) {
		return "", pqc.ErrInvalidInput
	}
	return o.Context, nil
}

func resolveContext(opts crypto.SignerOpts) (string, error) {
	switch o := opts.(type) {
	case nil:
		return "", nil
	case *pqc.SignOptions:
		return resolveSignOptions(o)
	case crypto.Hash:
		if o != 0 {
			return "", pqc.ErrInvalidInput
		}
		return "", nil
	default:
		return "", pqc.ErrInvalidInput
	}
}

// Security returns the security metadata for RFC 10073 composite ML-DSA-65+Ed25519.
func Security() pqc.Security {
	fipsMode := pqc.FIPSNone
	if mldsa.MLDSA65().Security().IsFIPS() {
		fipsMode = pqc.FIPSHybrid
	}
	return pqc.Security{
		Category:      pqc.Category3,
		IND:           pqc.INDNone,
		Reject:        pqc.RejectExplicit,
		ClassicalBits: 128,
		ConstantTime:  true,
		FIPS:          fipsMode,
		Status:        pqc.StatusFinal,
		Assumptions:   pqc.AssumptionECC | pqc.AssumptionStructuredLattice,
		Attrs:         pqc.AttrEUFCMA | pqc.AttrSUFCMA | pqc.AttrBUFF,
	}
}

// PublicKey is an immutable LAMPS composite ML-DSA-65+Ed25519 verification key.
type PublicKey struct {
	pq  *mldsa.PublicKey
	ed  ed25519.PublicKey
	raw [PublicKeySize]byte
	ok  bool
}

// NewPublicKey parses and validates a 1984-byte composite ML-DSA-65+Ed25519 public key.
func NewPublicKey(encoding []byte) (*PublicKey, error) {
	if !validComposite25519PKLenCore(len(encoding)) {
		return nil, pqc.ErrInvalidKey
	}
	pq, err := mldsa.NewPublicKey(mldsa.MLDSA65(), encoding[:mldsa.MLDSA65PublicKeySize])
	if err != nil {
		return nil, pqc.ErrInvalidKey
	}
	pk := &PublicKey{pq: pq, ok: true}
	copy(pk.raw[:], encoding)
	pk.ed = ed25519.PublicKey(pk.raw[mldsa.MLDSA65PublicKeySize:])
	return pk, nil
}

// Bytes returns a fresh copy of the 1984-byte composite public key.
func (pk *PublicKey) Bytes() []byte {
	if pk == nil || !pk.ok {
		return nil
	}
	out := make([]byte, PublicKeySize)
	copy(out, pk.raw[:])
	return out
}

// Equal reports whether pk and x represent the same composite public key.
func (pk *PublicKey) Equal(x crypto.PublicKey) bool {
	other, ok := x.(*PublicKey)
	if !ok || pk == nil || other == nil || !pk.ok || !other.ok {
		return false
	}
	return subtle.ConstantTimeCompare(pk.raw[:], other.raw[:]) == 1
}

// PrivateKey is a LAMPS composite ML-DSA-65+Ed25519 signing key implementing crypto.Signer and crypto.MessageSigner.
type PrivateKey struct {
	mu sync.RWMutex
	// +checklocks:mu
	destroyed bool
	// +checklocks:mu
	hasRootSeed bool
	// +checklocks:mu
	seed [SeedSize]byte
	// +checklocks:mu
	pqSeed [mldsa.SeedSize]byte
	// +checklocks:mu
	pq *mldsa.PrivateKey
	// +checklocks:mu
	ed  [ed25519.PrivateKeySize]byte
	pub *PublicKey
}

// GenerateKey generates a fresh random composite ML-DSA-65+Ed25519 private key.
func GenerateKey() (*PrivateKey, error) {
	var seed [SeedSize]byte
	_, _ = rand.Read(seed[:])
	sk, err := NewPrivateKey(seed[:])
	subtleext.Clear32(&seed)
	return sk, err
}

// NewPrivateKey derives a composite ML-DSA-65+Ed25519 private key deterministically from a 32-byte master seed.
func NewPrivateKey(seed []byte) (*PrivateKey, error) {
	if !validComposite25519SeedLenCore(len(seed)) {
		return nil, pqc.ErrInvalidKey
	}
	var expanded [comp25519ExpandedSeedSize]byte
	var lp [2]byte
	_ = encodeComposite25519LabelLenCore(&lp)
	parts := [...][]byte{[]byte(skgenDomain), lp[:], []byte(compositeLabel), seed}
	if fips140.Enabled() {
		sx := sha3.NewSHAKE256()
		for _, part := range parts {
			_, _ = sx.Write(part)
		}
		_, _ = sx.Read(expanded[:])
	} else {
		secretmem.Do(func() {
			xof := keccak.NewSHAKE256()
			for _, part := range parts {
				xof.Write(part)
			}
			xof.Read(expanded[:])
			xof.Zeroize()
		})
	}
	defer subtleext.ClearBytes(expanded[:])

	var pqSeed [comp25519PQSeedSize]byte
	var edSeed [comp25519EdSeedSize]byte
	splitComposite25519ExpandedSeedCore(&pqSeed, &edSeed, &expanded)
	defer subtleext.Clear32(&pqSeed)
	defer subtleext.Clear32(&edSeed)
	return newFromComponentSeeds(pqSeed[:], edSeed[:], seed)
}

// NewPrivateKeyFromComponentSeeds constructs a composite key from standard RFC 10073 component seeds
// (32-byte ML-DSA-65 seed and 32-byte Ed25519 seed).
func NewPrivateKeyFromComponentSeeds(mldsaSeed, ed25519Seed []byte) (*PrivateKey, error) {
	return newFromComponentSeeds(mldsaSeed, ed25519Seed, nil)
}

func newFromComponentSeeds(mldsaSeed, ed25519Seed, rootSeed []byte) (*PrivateKey, error) {
	compOK, hasRoot := validateComposite25519SeedsCore(len(mldsaSeed), len(ed25519Seed), len(rootSeed))
	if !compOK {
		return nil, pqc.ErrInvalidKey
	}
	pqSK, err := mldsa.NewPrivateKey(mldsa.MLDSA65(), mldsaSeed)
	if err != nil {
		return nil, err
	}
	edSK := ed25519.NewKeyFromSeed(ed25519Seed)
	defer subtleext.ClearBytes(edSK)
	if len(edSK) != ed25519.PrivateKeySize {
		pqSK.Destroy()
		return nil, pqc.ErrInvalidKey
	}

	var rawPK [PublicKeySize]byte
	if !packComposite25519PublicKeyCore(&rawPK, pqSK.PublicKey().Bytes(), edSK[ed25519.SeedSize:]) {
		pqSK.Destroy()
		return nil, pqc.ErrInvalidKey
	}

	pub := &PublicKey{pq: pqSK.PublicKey(), raw: rawPK, ok: true}
	pub.ed = ed25519.PublicKey(pub.raw[mldsa.MLDSA65PublicKeySize:])

	sk := &PrivateKey{pq: pqSK, pub: pub}
	copy(sk.pqSeed[:], mldsaSeed)
	copy(sk.ed[:], edSK)
	if hasRoot {
		copy(sk.seed[:], rootSeed)
		sk.hasRootSeed = true
	}
	return sk, nil
}

// PublicKey returns the immutable composite verification key corresponding to sk.
func (sk *PrivateKey) PublicKey() *PublicKey {
	if sk == nil {
		return nil
	}
	return sk.pub
}

// Public implements crypto.Signer.
func (sk *PrivateKey) Public() crypto.PublicKey {
	pk := sk.PublicKey()
	if pk == nil {
		return nil
	}
	return pk
}

// Seed returns a fresh copy of the 32-byte master seed, or pqc.ErrNoSeed if created from component seeds.
func (sk *PrivateKey) Seed() ([]byte, error) {
	out := make([]byte, SeedSize)
	if err := sk.SeedTo(out); err != nil {
		return nil, err
	}
	return out, nil
}

// SeedTo writes the 32-byte master seed into dst without allocating.
func (sk *PrivateKey) SeedTo(dst []byte) error {
	if sk == nil {
		return pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed {
		return pqc.ErrKeyDestroyed
	}
	if sk.pq == nil || sk.pub == nil {
		return pqc.ErrInvalidKey
	}
	if !sk.hasRootSeed {
		return pqc.ErrNoSeed
	}
	if !validComposite25519SeedLenCore(len(dst)) {
		return pqc.ErrShortBuffer
	}
	copy(dst, sk.seed[:])
	return nil
}

// ComponentSeeds returns fresh copies of the RFC 10073 component seeds (32-byte ML-DSA-65 seed, 32-byte Ed25519 seed).
func (sk *PrivateKey) ComponentSeeds() (mldsaSeed, ed25519Seed []byte, err error) {
	if sk == nil {
		return nil, nil, pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed {
		return nil, nil, pqc.ErrKeyDestroyed
	}
	if sk.pq == nil || sk.pub == nil {
		return nil, nil, pqc.ErrInvalidKey
	}
	pqOut := make([]byte, mldsa.SeedSize)
	edOut := make([]byte, ed25519.SeedSize)
	copy(pqOut, sk.pqSeed[:])
	copy(edOut, sk.ed[:ed25519.SeedSize])
	return pqOut, edOut, nil
}

// Sign implements crypto.Signer.
func (sk *PrivateKey) Sign(r io.Reader, msg []byte, opts crypto.SignerOpts) ([]byte, error) {
	return sk.signCore(r, msg, opts, false)
}

// SignMessage implements crypto.MessageSigner.
func (sk *PrivateKey) SignMessage(r io.Reader, msg []byte, opts crypto.SignerOpts) ([]byte, error) {
	return sk.signCore(r, msg, opts, false)
}

// SignDeterministic produces a deterministic composite ML-DSA-65+Ed25519 signature.
func (sk *PrivateKey) SignDeterministic(msg []byte, opts crypto.SignerOpts) ([]byte, error) {
	return sk.signCore(nil, msg, opts, true)
}

func (sk *PrivateKey) signCore(r io.Reader, msg []byte, opts crypto.SignerOpts, deterministic bool) ([]byte, error) {
	if sk == nil {
		return nil, pqc.ErrInvalidKey
	}
	ctxStr, err := resolveContext(opts)
	if err != nil {
		return nil, err
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed {
		return nil, pqc.ErrKeyDestroyed
	}
	if sk.pq == nil || sk.pub == nil {
		return nil, pqc.ErrInvalidKey
	}
	var mPrimeBuf [comp25519MPrimeMaxLen]byte
	defer subtleext.ClearBytes(mPrimeBuf[:])
	mPrime := buildSigningMessageRep(&mPrimeBuf, ctxStr, msg)

	pqOpts := &pqc.SignOptions{Context: compositeLabel}
	var pqSig []byte
	if deterministic {
		pqSig, err = sk.pq.SignDeterministic(mPrime, pqOpts)
	} else {
		pqSig, err = sk.pq.SignMessage(r, mPrime, pqOpts)
	}
	if err != nil {
		return nil, err
	}
	edKey := sk.ed
	var edSig []byte
	secretmem.Do(func() {
		edSig = ed25519.Sign(ed25519.PrivateKey(edKey[:]), mPrime)
		subtleext.ClearBytes(edKey[:])
	})
	sig := make([]byte, SignatureSize)
	if !packComposite25519SigCore(sig, pqSig, edSig) {
		return nil, pqc.ErrInvalidSignature
	}
	return sig, nil
}

func splitCompositeSig(sig []byte) (pqSig, edSig []byte, ok bool) {
	pqEnd, totalEnd, valid := validateComposite25519SigSplitCore(len(sig))
	if !valid || pqEnd < 0 || pqEnd > totalEnd || totalEnd > len(sig) {
		return nil, nil, false
	}
	return sig[:pqEnd], sig[pqEnd:totalEnd], true
}

// Verify checks a composite ML-DSA-65+Ed25519 signature; both components must be valid.
func Verify(pk *PublicKey, msg, sig []byte, opts *pqc.SignOptions) error {
	if pk == nil || !pk.ok {
		return pqc.ErrInvalidKey
	}
	ctxStr, err := resolveContext(opts)
	if err != nil {
		return err
	}
	pqSig, edSig, ok := splitCompositeSig(sig)
	if !ok {
		return pqc.ErrInvalidSignature
	}
	var mPrimeBuf [comp25519MPrimeMaxLen]byte
	mPrime := buildCompositeMessageRep(&mPrimeBuf, ctxStr, msg)
	if err := mldsa.Verify(pk.pq, mPrime, pqSig, &pqc.SignOptions{Context: compositeLabel}); err != nil {
		return pqc.ErrInvalidSignature
	}
	if !ed25519.Verify(pk.ed, mPrime, edSig) {
		return pqc.ErrInvalidSignature
	}
	return nil
}

// Destroy wipes private key material and marks sk unusable. Repeated calls are idempotent.
func (sk *PrivateKey) Destroy() {
	if sk == nil {
		return
	}
	sk.mu.Lock()
	defer sk.mu.Unlock()
	if sk.destroyed || (sk.pq == nil && sk.pub == nil) {
		return
	}
	subtleext.Clear32(&sk.seed)
	subtleext.Clear32(&sk.pqSeed)
	subtleext.ClearBytes(sk.ed[:])
	if sk.pq != nil {
		sk.pq.Destroy()
		sk.pq = nil
	}
	sk.hasRootSeed = false
	sk.destroyed = true
}

// Equal compares two composite private keys in constant time without lock-order deadlocks.
func (sk *PrivateKey) Equal(x crypto.PrivateKey) bool {
	other, ok := x.(*PrivateKey)
	if !ok || sk == nil || other == nil {
		return false
	}
	if sk == other {
		sk.mu.RLock()
		alive := !sk.destroyed && sk.pq != nil && sk.pub != nil
		sk.mu.RUnlock()
		return alive
	}
	var a, b [mldsa.SeedSize + ed25519.SeedSize]byte
	okA := sk.copyComponentSnapshot(&a)
	okB := other.copyComponentSnapshot(&b)
	eq := okA && okB && subtle.ConstantTimeCompare(a[:], b[:]) == 1
	subtleext.ClearBytes(a[:])
	subtleext.ClearBytes(b[:])
	return eq
}

func (sk *PrivateKey) copyComponentSnapshot(dst *[mldsa.SeedSize + ed25519.SeedSize]byte) bool {
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed || sk.pq == nil || sk.pub == nil {
		return false
	}
	copy(dst[:mldsa.SeedSize], sk.pqSeed[:])
	copy(dst[mldsa.SeedSize:], sk.ed[:ed25519.SeedSize])
	return true
}
