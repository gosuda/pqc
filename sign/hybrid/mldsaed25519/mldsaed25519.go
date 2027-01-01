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
	"gosuda.org/pqc/internal/entropy"
	"gosuda.org/pqc/internal/keccak"
	"gosuda.org/pqc/internal/policy"
	"gosuda.org/pqc/internal/secretmem"
	"gosuda.org/pqc/internal/signadapter"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/rng"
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
	if mldsa.MLDSA65().Security().FIPS == pqc.FIPSDelegated {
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

// Support reports the availability of key generation and imports.
func Support(op pqc.Operation) pqc.OperationSupport {
	switch op {
	case pqc.OpImportPublicKey:
		return mldsa.MLDSA65().Support(op)
	case pqc.OpGenerateKey, pqc.OpImportSeed:
		s := mldsa.MLDSA65().Support(pqc.OpImportSeed)
		if s.Allowed && (s.Backend != pqc.BackendStandard || !fips140.Enabled()) {
			s.Backend = pqc.BackendMixed
		}
		return s
	default:
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
}

// PublicKey is an immutable LAMPS composite ML-DSA-65+Ed25519 verification key.
type PublicKey struct {
	pq  *mldsa.PublicKey
	ed  ed25519.PublicKey
	raw [PublicKeySize]byte
	ok  bool
}

// ImportPublicKey parses and validates a 1984-byte composite ML-DSA-65+Ed25519 public key.
func ImportPublicKey(encoding []byte) (*PublicKey, error) {
	if !validComposite25519PKLenCore(len(encoding)) {
		return nil, pqc.ErrInvalidKey
	}
	pq, err := mldsa.MLDSA65().ImportPublicKey(encoding[:mldsa.MLDSA65PublicKeySize])
	if err != nil {
		return nil, err
	}
	pk := &PublicKey{pq: pq, ok: true}
	copy(pk.raw[:], encoding)
	pk.ed = ed25519.PublicKey(pk.raw[mldsa.MLDSA65PublicKeySize:])
	return pk, nil
}

// ExportRaw returns a fresh copy of the 1984-byte composite public key.
func (pk *PublicKey) ExportRaw() ([]byte, error) {
	if pk == nil || !pk.ok {
		return nil, pqc.ErrInvalidKey
	}
	raw := pk.raw
	return raw[:], nil
}

// Support reports the availability of verification and raw export on pk.
func (pk *PublicKey) Support(op pqc.Operation) pqc.OperationSupport {
	if pk == nil || !pk.ok {
		return policy.Deny(pqc.ErrInvalidKey)
	}
	switch op {
	case pqc.OpVerify:
		return withStandardComponent(pk.pq.Support(op))
	case pqc.OpExportRaw:
		return policy.Allow(pqc.BackendLocal)
	default:
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
}

func withStandardComponent(s pqc.OperationSupport) pqc.OperationSupport {
	if s.Allowed && s.Backend != pqc.BackendStandard {
		s.Backend = pqc.BackendMixed
	}
	return s
}

// Equal reports whether pk and x represent the same composite public key.
func (pk *PublicKey) Equal(x crypto.PublicKey) bool {
	other, ok := x.(*PublicKey)
	if !ok || pk == nil || other == nil || !pk.ok || !other.ok {
		return false
	}
	return subtle.ConstantTimeCompare(pk.raw[:], other.raw[:]) == 1
}

// PrivateKey is a LAMPS composite ML-DSA-65+Ed25519 signing key.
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
	if err := Support(pqc.OpGenerateKey).Reason; err != nil {
		return nil, err
	}
	var seed [SeedSize]byte
	_, _ = rand.Read(seed[:])
	return importGeneratedSeed(&seed)
}

// GenerateKeyWithRNG generates a fresh composite private key using provider.
func GenerateKeyWithRNG(provider rng.Provider) (*PrivateKey, error) {
	if err := Support(pqc.OpGenerateKey).Reason; err != nil {
		return nil, err
	}
	var seed [SeedSize]byte
	if err := entropy.Fill(provider, seed[:]); err != nil {
		return nil, err
	}
	return importGeneratedSeed(&seed)
}

func importGeneratedSeed(seed *[SeedSize]byte) (*PrivateKey, error) {
	sk, err := ImportSeed(seed[:])
	subtleext.Clear32(seed)
	return sk, err
}

// ImportSeed derives a composite ML-DSA-65+Ed25519 private key from a 32-byte master seed.
func ImportSeed(seed []byte) (*PrivateKey, error) {
	if !validComposite25519SeedLenCore(len(seed)) {
		return nil, pqc.ErrInvalidKey
	}
	if err := Support(pqc.OpImportSeed).Reason; err != nil {
		return nil, err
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

// ImportComponentSeeds constructs a composite key from RFC 10073 component seeds
// (32-byte ML-DSA-65 seed and 32-byte Ed25519 seed). It does not set a master seed.
func ImportComponentSeeds(mldsaSeed, ed25519Seed []byte) (*PrivateKey, error) {
	return newFromComponentSeeds(mldsaSeed, ed25519Seed, nil)
}

func newFromComponentSeeds(mldsaSeed, ed25519Seed, rootSeed []byte) (*PrivateKey, error) {
	compOK, hasRoot := validateComposite25519SeedsCore(len(mldsaSeed), len(ed25519Seed), len(rootSeed))
	if !compOK {
		return nil, pqc.ErrInvalidKey
	}
	pqSK, err := mldsa.MLDSA65().ImportSeed(mldsaSeed)
	if err != nil {
		return nil, err
	}
	pqRaw, err := pqSK.PublicKey().ExportRaw()
	if err != nil {
		pqSK.Destroy()
		return nil, err
	}
	pub := &PublicKey{pq: pqSK.PublicKey(), ok: true}
	sk := &PrivateKey{pq: pqSK, pub: pub}
	edSK := ed25519.NewKeyFromSeed(ed25519Seed)
	copy(sk.ed[:], edSK)
	subtleext.ClearBytes(edSK)

	if !packComposite25519PublicKeyCore(&pub.raw, pqRaw, sk.ed[ed25519.SeedSize:]) {
		sk.Destroy()
		return nil, pqc.ErrInvalidKey
	}
	pub.ed = ed25519.PublicKey(pub.raw[mldsa.MLDSA65PublicKeySize:])
	copy(sk.pqSeed[:], mldsaSeed)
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

// Public returns the verification key corresponding to sk, or nil if uninitialized.
func (sk *PrivateKey) Public() crypto.PublicKey {
	pk := sk.PublicKey()
	if pk == nil {
		return nil
	}
	return pk
}

// Support reports the availability of signing with default entropy and master seed export.
func (sk *PrivateKey) Support(op pqc.Operation) pqc.OperationSupport {
	if sk == nil {
		return policy.Deny(pqc.ErrInvalidKey)
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	return sk.supportLocked(op)
}

// +checklocksread:sk.mu
func (sk *PrivateKey) supportLocked(op pqc.Operation) pqc.OperationSupport {
	if err := sk.activeLocked(); err != nil {
		return policy.Deny(err)
	}
	switch op {
	case pqc.OpSign, pqc.OpSignDeterministic:
		return withStandardComponent(sk.pq.Support(op))
	case pqc.OpExportSeed:
		if !sk.hasRootSeed {
			return policy.Deny(pqc.ErrNoSeed)
		}
		return policy.Allow(pqc.BackendLocal)
	default:
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
}

// +checklocksread:sk.mu
func (sk *PrivateKey) activeLocked() error {
	if sk.destroyed {
		return pqc.ErrKeyDestroyed
	}
	if sk.pq == nil {
		return pqc.ErrInvalidKey
	}
	return nil
}

func (sk *PrivateKey) signingKey() (*mldsa.PrivateKey, error) {
	if sk == nil {
		return nil, pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if err := sk.activeLocked(); err != nil {
		return nil, err
	}
	return sk.pq, nil
}

// ExportSeed returns a fresh copy of the master seed, or pqc.ErrNoSeed if imported from component seeds.
func (sk *PrivateKey) ExportSeed() ([]byte, error) {
	out := new([SeedSize]byte)
	if err := sk.exportSeed(out); err != nil {
		return nil, err
	}
	return out[:], nil
}

func (sk *PrivateKey) exportSeed(out *[SeedSize]byte) error {
	if sk == nil {
		return pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if err := sk.supportLocked(pqc.OpExportSeed).Reason; err != nil {
		return err
	}
	*out = sk.seed
	return nil
}

// ExportComponentSeeds returns fresh copies of the RFC 10073 component seeds
// (32-byte ML-DSA-65 seed and 32-byte Ed25519 seed).
func (sk *PrivateKey) ExportComponentSeeds() (mldsaSeed, ed25519Seed []byte, err error) {
	if sk == nil {
		return nil, nil, pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if err := sk.activeLocked(); err != nil {
		return nil, nil, err
	}
	pqOut := make([]byte, mldsa.SeedSize)
	edOut := make([]byte, ed25519.SeedSize)
	copy(pqOut, sk.pqSeed[:])
	copy(edOut, sk.ed[:ed25519.SeedSize])
	return pqOut, edOut, nil
}

// Options configures composite signing. Context is limited to 255 bytes.
// A nil RNG uses crypto/rand. Deterministic signing does not accept an RNG.
type Options struct {
	Context string
	RNG     rng.Provider
}

// Sign produces a randomized composite signature with an empty context.
func (sk *PrivateKey) Sign(msg []byte) ([]byte, error) {
	return sk.SignWithOptions(msg, Options{})
}

// SignWithOptions produces a randomized composite signature using opts.
func (sk *PrivateKey) SignWithOptions(msg []byte, opts Options) ([]byte, error) {
	return sk.sign(msg, opts, pqc.OpSign)
}

// SignDeterministic produces a deterministic composite signature with an empty context.
func (sk *PrivateKey) SignDeterministic(msg []byte) ([]byte, error) {
	return sk.SignDeterministicWithOptions(msg, Options{})
}

// SignDeterministicWithOptions produces a deterministic composite signature using opts.Context.
func (sk *PrivateKey) SignDeterministicWithOptions(msg []byte, opts Options) ([]byte, error) {
	return sk.sign(msg, opts, pqc.OpSignDeterministic)
}

// AsSigner returns a standard signer borrowing sk. Both signing methods take the original message.
func (sk *PrivateKey) AsSigner() crypto.MessageSigner {
	return signadapter.New(sk.Public, sk.signAdapter, sk.signAdapter)
}

func (sk *PrivateKey) signAdapter(_ io.Reader, msg []byte, opts crypto.SignerOpts) ([]byte, error) {
	ctx, err := resolveContext(opts)
	if err != nil {
		return nil, err
	}
	return sk.SignWithOptions(msg, Options{Context: ctx})
}

func (sk *PrivateKey) sign(msg []byte, opts Options, op pqc.Operation) ([]byte, error) {
	pqKey, err := sk.signingKey()
	if err != nil {
		return nil, err
	}
	if len(opts.Context) > comp25519MaxCtxLen {
		return nil, pqc.ErrContextTooLong
	}
	var mPrimeBuf [comp25519MPrimeMaxLen]byte
	defer subtleext.ClearBytes(mPrimeBuf[:])
	mPrime := buildSigningMessageRep(&mPrimeBuf, opts.Context, msg)

	pqOpts := mldsa.Options{Context: compositeLabel, RNG: opts.RNG}
	var pqSig []byte
	if op == pqc.OpSignDeterministic {
		pqSig, err = pqKey.SignDeterministicWithOptions(mPrime, pqOpts)
	} else {
		// ML-DSA calls an external provider without either key's lock held.
		pqSig, err = pqKey.SignWithOptions(mPrime, pqOpts)
	}
	if err != nil {
		return nil, err
	}
	return sk.finishSignature(mPrime, pqSig)
}

func (sk *PrivateKey) finishSignature(mPrime, pqSig []byte) ([]byte, error) {
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if err := sk.activeLocked(); err != nil {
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

// Verify checks a composite signature with an empty context. Both components must be valid.
func (pk *PublicKey) Verify(msg, sig []byte) error {
	return pk.VerifyContext(msg, sig, "")
}

// VerifyContext checks both components of a composite signature with the specified context.
func (pk *PublicKey) VerifyContext(msg, sig []byte, ctx string) error {
	if pk == nil || !pk.ok {
		return pqc.ErrInvalidKey
	}
	if len(ctx) > comp25519MaxCtxLen {
		return pqc.ErrContextTooLong
	}
	pqSig, edSig, ok := splitCompositeSig(sig)
	if !ok {
		return pqc.ErrInvalidSignature
	}
	var mPrimeBuf [comp25519MPrimeMaxLen]byte
	mPrime := buildCompositeMessageRep(&mPrimeBuf, ctx, msg)
	if err := pk.pq.VerifyContext(mPrime, pqSig, compositeLabel); err != nil {
		return err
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
