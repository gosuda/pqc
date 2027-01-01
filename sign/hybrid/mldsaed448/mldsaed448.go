package mldsaed448

import (
	"crypto"
	"crypto/rand"
	"crypto/subtle"
	"io"
	"sync"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/ed448"
	"gosuda.org/pqc/internal/keccak"
	"gosuda.org/pqc/internal/secretmem"
	"gosuda.org/pqc/internal/subtleext"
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
	if mldsa.MLDSA87().Security().IsFIPS() {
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

// PublicKey is an immutable LAMPS composite ML-DSA-87+Ed448 verification key.
type PublicKey struct {
	pq  *mldsa.PublicKey
	ed  [ed448.PublicKeySize]byte
	raw [PublicKeySize]byte
	ok  bool
}

// NewPublicKey parses and validates a 2649-byte composite ML-DSA-87+Ed448 public key.
// Non-canonical Ed448 encodings, off-curve points, and 4-torsion small-order points are rejected.
func NewPublicKey(encoding []byte) (*PublicKey, error) {
	if !validComposite448PKLenCore(len(encoding)) {
		return nil, pqc.ErrInvalidKey
	}
	var edPub [ed448.PublicKeySize]byte
	if !splitComposite448EdPKCore(&edPub, encoding) {
		return nil, pqc.ErrInvalidKey
	}
	if !ed448.ValidatePublicKey(&edPub) {
		return nil, pqc.ErrInvalidKey
	}
	pq, err := mldsa.NewPublicKey(mldsa.MLDSA87(), encoding[:mldsa.MLDSA87PublicKeySize])
	if err != nil {
		return nil, pqc.ErrInvalidKey
	}
	pk := &PublicKey{pq: pq, ed: edPub, ok: true}
	copy(pk.raw[:], encoding)
	return pk, nil
}

// Bytes returns a fresh copy of the 2649-byte composite public key.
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

// PrivateKey is a LAMPS composite ML-DSA-87+Ed448 signing key implementing crypto.Signer and crypto.MessageSigner.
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
	ed  [ed448.PrivateKeySize]byte
	pub *PublicKey
}

// GenerateKey generates a fresh random composite ML-DSA-87+Ed448 private key.
func GenerateKey() (*PrivateKey, error) {
	var seed [SeedSize]byte
	_, _ = rand.Read(seed[:])
	sk, err := NewPrivateKey(seed[:])
	subtleext.Clear32(&seed)
	return sk, err
}

// NewPrivateKey derives a composite ML-DSA-87+Ed448 private key deterministically from a 32-byte master seed.
func NewPrivateKey(seed []byte) (*PrivateKey, error) {
	if !validComposite448SeedLenCore(len(seed)) {
		return nil, pqc.ErrInvalidKey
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

// NewPrivateKeyFromComponentSeeds constructs a composite key from standard RFC 10073 component seeds
// (32-byte ML-DSA-87 seed and 57-byte Ed448 seed).
func NewPrivateKeyFromComponentSeeds(mldsaSeed, ed448Seed []byte) (*PrivateKey, error) {
	return newFromComponentSeeds(mldsaSeed, ed448Seed, nil)
}

func newFromComponentSeeds(mldsaSeed, ed448Seed, rootSeed []byte) (*PrivateKey, error) {
	compOK, hasRoot := validateComposite448SeedsCore(len(mldsaSeed), len(ed448Seed), len(rootSeed))
	if !compOK {
		return nil, pqc.ErrInvalidKey
	}
	pqSK, err := mldsa.NewPrivateKey(mldsa.MLDSA87(), mldsaSeed)
	if err != nil {
		return nil, err
	}
	var edSeed [ed448.SeedSize]byte
	copy(edSeed[:], ed448Seed)
	var edSK [ed448.PrivateKeySize]byte
	secretmem.Do(func() {
		ed448.NewKeyFromSeed(&edSeed, &edSK)
	})
	subtleext.ClearBytes(edSeed[:])
	defer subtleext.ClearBytes(edSK[:])

	var rawPK [PublicKeySize]byte
	if !packComposite448PublicKeyCore(&rawPK, pqSK.PublicKey().Bytes(), edSK[ed448.SeedSize:]) {
		pqSK.Destroy()
		return nil, pqc.ErrInvalidKey
	}

	pub := &PublicKey{pq: pqSK.PublicKey(), raw: rawPK, ok: true}
	copy(pub.ed[:], rawPK[mldsa.MLDSA87PublicKeySize:])

	sk := &PrivateKey{pq: pqSK, ed: edSK, pub: pub}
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
	if !validComposite448SeedLenCore(len(dst)) {
		return pqc.ErrShortBuffer
	}
	copy(dst, sk.seed[:])
	return nil
}

// ComponentSeeds returns fresh copies of the RFC 10073 component seeds (32-byte ML-DSA-87 seed, 57-byte Ed448 seed).
func (sk *PrivateKey) ComponentSeeds() (mldsaSeed, ed448Seed []byte, err error) {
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
	edOut := make([]byte, ed448.SeedSize)
	copy(pqOut, sk.pqSeed[:])
	copy(edOut, sk.ed[:ed448.SeedSize])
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

// SignDeterministic produces a deterministic composite ML-DSA-87+Ed448 signature.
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
	var mPrimeBuf [comp448MPrimeMaxLen]byte
	defer subtleext.ClearBytes(mPrimeBuf[:])
	var mPrime []byte
	secretmem.Do(func() {
		mPrime = buildCompositeMessageRep(&mPrimeBuf, ctxStr, msg)
	})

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
	var edSig [ed448.SignatureSize]byte
	secretmem.Do(func() {
		ed448.Sign(&edKey, mPrime, nil, &edSig)
		subtleext.ClearBytes(edKey[:])
	})
	sig := make([]byte, SignatureSize)
	if !packComposite448SigCore(sig, pqSig, &edSig) {
		return nil, pqc.ErrInvalidSignature
	}
	return sig, nil
}

// Verify checks a composite ML-DSA-87+Ed448 signature; both components must be valid.
func Verify(pk *PublicKey, msg, sig []byte, opts *pqc.SignOptions) error {
	if pk == nil || !pk.ok {
		return pqc.ErrInvalidKey
	}
	ctxStr, err := resolveContext(opts)
	if err != nil {
		return err
	}
	if !validComposite448SigLenCore(len(sig)) {
		return pqc.ErrInvalidSignature
	}
	var mPrimeBuf [comp448MPrimeMaxLen]byte
	mPrime := buildCompositeMessageRep(&mPrimeBuf, ctxStr, msg)

	pqSig := sig[:mldsa.MLDSA87SignatureSize]
	var edSig [ed448.SignatureSize]byte
	if !splitComposite448EdSigCore(&edSig, sig) {
		return pqc.ErrInvalidSignature
	}
	if err := mldsa.Verify(pk.pq, mPrime, pqSig, &pqc.SignOptions{Context: compositeLabel}); err != nil {
		return pqc.ErrInvalidSignature
	}
	if !ed448.Verify(&pk.ed, mPrime, nil, &edSig) {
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
	copy(dst[mldsa.SeedSize:], sk.ed[:ed448.SeedSize])
	return true
}
