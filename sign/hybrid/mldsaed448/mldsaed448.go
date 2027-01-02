package mldsaed448

import (
	"crypto"
	"crypto/rand"
	"crypto/subtle"
	"io"
	"sync"

	"gosuda.org/pqc"
	"gosuda.org/pqc/curve/ed448"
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
	// PublicKeySize is ML-DSA-87 PK (2592B) || Ed448 PK (57B) = 2649B.
	PublicKeySize = mldsa.MLDSA87PublicKeySize + ed448.PublicKeySize
	// SignatureSize is ML-DSA-87 Sig (4627B) || Ed448 Sig (114B) = 4741B.
	SignatureSize = mldsa.MLDSA87SignatureSize + ed448.SignatureSize

	preHashSize = 64
)

func buildCompositeMessageRep(dst *[comp448MPrimeMaxLen]byte, ctxStr string, msg []byte) []byte {
	cLen := len(ctxStr)
	if cLen > comp448MaxCtxLen {
		return nil
	}
	var prefixBuf [comp448PrefixLen]byte
	var lblBuf [comp448LabelLen]byte
	var ctxBuf [comp448MaxCtxLen]byte
	copy(prefixBuf[:], compositePrefix)
	copy(lblBuf[:], compositeLabel)
	copy(ctxBuf[:], ctxStr)
	var digest [preHashSize]byte
	xof := keccak.NewSHAKE256()
	xof.Write(msg)
	xof.Read(digest[:])
	xof.Zeroize()

	ctxEnd, ok := encodeComposite448HeaderCore(dst, &prefixBuf, &lblBuf, ctxBuf[:cLen])
	if !ok {
		return nil
	}
	n, ok := appendComposite448DigestCore(dst, ctxEnd, &digest)
	if !ok || n < 0 || n > len(dst) {
		return nil
	}
	return dst[:n]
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
	if !validateComposite448OptionCore(len(o.Context), o.ExternalMu, uint8(ph), hashID) {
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

// Security returns the security metadata for RFC 10073 composite ML-DSA-87+Ed448.
func Security() pqc.Security {
	fipsMode := pqc.FIPSNone
	if mldsa.MLDSA87().Security().FIPS == pqc.FIPSDelegated {
		fipsMode = pqc.FIPSHybrid
	}
	return pqc.Security{
		Category:      pqc.Category5,
		IND:           pqc.INDNone,
		Reject:        pqc.RejectExplicit,
		ClassicalBits: 224,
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
	case pqc.OpGenerateKey, pqc.OpImportSeed:
		return withLocalComponent(mldsa.MLDSA87().Support(pqc.OpImportSeed))
	case pqc.OpImportPublicKey:
		return withLocalComponent(mldsa.MLDSA87().Support(op))
	default:
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
}

// PublicKey is an immutable LAMPS composite ML-DSA-87+Ed448 verification key.
type PublicKey struct {
	pq  *mldsa.PublicKey
	ed  *ed448.PublicKey
	raw [PublicKeySize]byte
	ok  bool
}

// ImportPublicKey parses and validates a 2649-byte composite ML-DSA-87+Ed448 public key.
// Non-canonical Ed448 encodings, off-curve points, and 4-torsion small-order points are rejected.
func ImportPublicKey(encoding []byte) (*PublicKey, error) {
	if !validComposite448PKLenCore(len(encoding)) {
		return nil, pqc.ErrInvalidKey
	}
	var edPub [ed448.PublicKeySize]byte
	if !splitComposite448EdPKCore(&edPub, encoding) {
		return nil, pqc.ErrInvalidKey
	}
	ed, err := ed448.ImportPublicKey(edPub[:])
	if err != nil {
		return nil, err
	}
	pq, err := mldsa.MLDSA87().ImportPublicKey(encoding[:mldsa.MLDSA87PublicKeySize])
	if err != nil {
		return nil, err
	}
	pk := &PublicKey{pq: pq, ed: ed, ok: true}
	copy(pk.raw[:], encoding)
	return pk, nil
}

// ExportRaw returns a fresh copy of the 2649-byte composite public key.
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
		return withLocalComponent(pk.pq.Support(op))
	case pqc.OpExportRaw:
		return policy.Allow(pqc.BackendLocal)
	default:
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
}

func withLocalComponent(s pqc.OperationSupport) pqc.OperationSupport {
	if s.Allowed && s.Backend != pqc.BackendLocal {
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

// PrivateKey is a LAMPS composite ML-DSA-87+Ed448 signing key.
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
	ed *ed448.PrivateKey
	// +checklocks:mu
	edSeed [ed448.SeedSize]byte
	pub    *PublicKey
}

// GenerateKey generates a fresh random composite ML-DSA-87+Ed448 private key.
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

// ImportSeed derives a composite ML-DSA-87+Ed448 private key from a 32-byte master seed.
func ImportSeed(seed []byte) (*PrivateKey, error) {
	if !validComposite448SeedLenCore(len(seed)) {
		return nil, pqc.ErrInvalidKey
	}
	if err := Support(pqc.OpImportSeed).Reason; err != nil {
		return nil, err
	}
	var pqSeed [comp448PQSeedSize]byte
	var edSeed [comp448EdSeedSize]byte
	secretmem.Do(func() {
		var expanded [comp448ExpandedSeedSize]byte
		xof := keccak.NewSHAKE256()
		xof.Write([]byte(skgenDomain))
		var lp [2]byte
		_ = encodeComposite448LabelLenCore(&lp)
		xof.Write(lp[:])
		xof.Write([]byte(compositeLabel))
		xof.Write(seed)
		xof.Read(expanded[:])
		xof.Zeroize()
		splitComposite448ExpandedSeedCore(&pqSeed, &edSeed, &expanded)
		subtleext.ClearBytes(expanded[:])
	})
	defer subtleext.Clear32(&pqSeed)
	defer subtleext.ClearBytes(edSeed[:])
	return newFromComponentSeeds(pqSeed[:], edSeed[:], seed)
}

// ImportComponentSeeds constructs a composite key from RFC 10073 component seeds
// (32-byte ML-DSA-87 seed and 57-byte Ed448 seed). It does not set a master seed.
func ImportComponentSeeds(mldsaSeed, ed448Seed []byte) (*PrivateKey, error) {
	return newFromComponentSeeds(mldsaSeed, ed448Seed, nil)
}

func newFromComponentSeeds(mldsaSeed, ed448Seed, rootSeed []byte) (*PrivateKey, error) {
	compOK, hasRoot := validateComposite448SeedsCore(len(mldsaSeed), len(ed448Seed), len(rootSeed))
	if !compOK {
		return nil, pqc.ErrInvalidKey
	}
	pqSK, err := mldsa.MLDSA87().ImportSeed(mldsaSeed)
	if err != nil {
		return nil, err
	}
	edSK, err := ed448.ImportSeed(ed448Seed)
	if err != nil {
		pqSK.Destroy()
		return nil, err
	}
	pub, err := packPublicKeys(pqSK.PublicKey(), edSK.PublicKey())
	if err != nil {
		pqSK.Destroy()
		edSK.Destroy()
		return nil, err
	}

	sk := &PrivateKey{pq: pqSK, ed: edSK, pub: pub}
	copy(sk.pqSeed[:], mldsaSeed)
	copy(sk.edSeed[:], ed448Seed)
	if hasRoot {
		copy(sk.seed[:], rootSeed)
		sk.hasRootSeed = true
	}
	return sk, nil
}

func packPublicKeys(pq *mldsa.PublicKey, ed *ed448.PublicKey) (*PublicKey, error) {
	pqRaw, err := pq.ExportRaw()
	if err != nil {
		return nil, err
	}
	edRaw, err := ed.ExportRaw()
	if err != nil {
		return nil, err
	}
	pk := &PublicKey{pq: pq, ed: ed, ok: true}
	if !packComposite448PublicKeyCore(&pk.raw, pqRaw, edRaw) {
		return nil, pqc.ErrInvalidKey
	}
	return pk, nil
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
		return withLocalComponent(sk.pq.Support(op))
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
// (32-byte ML-DSA-87 seed and 57-byte Ed448 seed).
func (sk *PrivateKey) ExportComponentSeeds() (mldsaSeed, ed448Seed []byte, err error) {
	if sk == nil {
		return nil, nil, pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if err := sk.activeLocked(); err != nil {
		return nil, nil, err
	}
	pqOut := make([]byte, mldsa.SeedSize)
	edOut := make([]byte, ed448.SeedSize)
	copy(pqOut, sk.pqSeed[:])
	copy(edOut, sk.edSeed[:])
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
	if len(opts.Context) > comp448MaxCtxLen {
		return nil, pqc.ErrContextTooLong
	}
	var mPrimeBuf [comp448MPrimeMaxLen]byte
	defer subtleext.ClearBytes(mPrimeBuf[:])
	var mPrime []byte
	secretmem.Do(func() {
		mPrime = buildCompositeMessageRep(&mPrimeBuf, opts.Context, msg)
	})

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
	edSigBytes, err := sk.ed.Sign(mPrime)
	if err != nil {
		return nil, err
	}
	var edSig [ed448.SignatureSize]byte
	copy(edSig[:], edSigBytes)
	sig := make([]byte, SignatureSize)
	if !packComposite448SigCore(sig, pqSig, &edSig) {
		return nil, pqc.ErrInvalidSignature
	}
	return sig, nil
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
	if len(ctx) > comp448MaxCtxLen {
		return pqc.ErrContextTooLong
	}
	if !validComposite448SigLenCore(len(sig)) {
		return pqc.ErrInvalidSignature
	}
	var mPrimeBuf [comp448MPrimeMaxLen]byte
	mPrime := buildCompositeMessageRep(&mPrimeBuf, ctx, msg)

	pqSig := sig[:mldsa.MLDSA87SignatureSize]
	var edSig [ed448.SignatureSize]byte
	if !splitComposite448EdSigCore(&edSig, sig) {
		return pqc.ErrInvalidSignature
	}
	if err := pk.pq.VerifyContext(mPrime, pqSig, compositeLabel); err != nil {
		return err
	}
	return pk.ed.Verify(mPrime, edSig[:])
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
	subtleext.ClearBytes(sk.edSeed[:])
	if sk.ed != nil {
		sk.ed.Destroy()
		sk.ed = nil
	}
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
	var a, b [mldsa.SeedSize + ed448.SeedSize]byte
	okA := sk.copyComponentSnapshot(&a)
	okB := other.copyComponentSnapshot(&b)
	eq := okA && okB && subtle.ConstantTimeCompare(a[:], b[:]) == 1
	subtleext.ClearBytes(a[:])
	subtleext.ClearBytes(b[:])
	return eq
}

func (sk *PrivateKey) copyComponentSnapshot(dst *[mldsa.SeedSize + ed448.SeedSize]byte) bool {
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed || sk.pq == nil || sk.pub == nil {
		return false
	}
	copy(dst[:mldsa.SeedSize], sk.pqSeed[:])
	copy(dst[mldsa.SeedSize:], sk.edSeed[:])
	return true
}
