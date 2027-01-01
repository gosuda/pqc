// Package faest implements an experimental clean-room v0 track of NIST Round 3
// FAEST v2 signatures based on the AES one-way function and VOLE-in-the-Head
// QuickSilver ZK proofs.
//
// Secret-bearing keygen and signing compute paths use constant-time,
// hardware-division-free table-free AES arithmetic, VOLEitH witness evaluation,
// Layer 1 Gobra-verified parameter, layout, and key-schedule bounds cores, and
// internal/secretmem.Do erasure wrappers.
package faest

import (
	"crypto"
	"crypto/sha3"
	"crypto/subtle"
	"io"
	"sync"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/policy"
	"gosuda.org/pqc/internal/secretmem"
	"gosuda.org/pqc/internal/signadapter"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/rng"
	"gosuda.org/pqc/sign/exp/internal/sigapi"
	"gosuda.org/pqc/sign/exp/internal/voleith"
)

const (
	domMu  = "gosuda.pqc.exp.faest.v1.mu"
	domRho = "gosuda.pqc.exp.faest.v1.rho"
)

// Parameters identifies a FAEST parameter set (AES-128/192/256 OWF + VOLEitH).
type Parameters struct {
	id       uint8
	name     string
	keyBytes int
	blocks   int // 1 block for AES-128, 2 blocks for AES-192/256
	rounds   int
	ksSBoxes int
}

func FAEST128f() Parameters {
	return Parameters{id: 1, name: "FAEST-128f", keyBytes: 16, blocks: 1, rounds: 10, ksSBoxes: 40}
}

func FAEST128s() Parameters {
	return Parameters{id: 2, name: "FAEST-128s", keyBytes: 16, blocks: 1, rounds: 10, ksSBoxes: 40}
}

func FAEST192f() Parameters {
	return Parameters{id: 3, name: "FAEST-192f", keyBytes: 24, blocks: 2, rounds: 12, ksSBoxes: 32}
}

func FAEST256f() Parameters {
	return Parameters{id: 4, name: "FAEST-256f", keyBytes: 32, blocks: 2, rounds: 14, ksSBoxes: 52}
}

func (p Parameters) voleCfg() voleith.Config {
	switch p.id {
	case 1:
		return voleith.Config{
			Field:       voleith.Field128(),
			Depths:      []uint8{8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8},
			WitnessBits: (16 + 40 + 160) * 8,
		}
	case 2:
		return voleith.Config{
			Field:       voleith.Field128(),
			Depths:      []uint8{12, 12, 12, 12, 12, 12, 12, 11, 11, 11, 11},
			WitnessBits: (16 + 40 + 160) * 8,
		}
	case 3:
		return voleith.Config{
			Field:       voleith.Field192(),
			Depths:      []uint8{8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8},
			WitnessBits: (24 + 32 + 2*12*16) * 8,
		}
	case 4:
		return voleith.Config{
			Field:       voleith.Field256(),
			Depths:      []uint8{8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8},
			WitnessBits: (32 + 52 + 2*14*16) * 8,
		}
	default:
		return voleith.Config{}
	}
}

func (p Parameters) valid() bool { return validFAESTParamID(p.id) }
func (p Parameters) String() string {
	if !p.valid() {
		return "faest-invalid"
	}
	return p.name
}

func (p Parameters) layout() (faestCircuitLayout, bool) {
	spec, ok := faestParamSpecForID(p.id)
	if !ok {
		return faestCircuitLayout{}, false
	}
	return faestComputeLayout(spec)
}

// PublicKeySize returns len(x) + len(y) = 2 * blocks * 16 bytes.
func (p Parameters) PublicKeySize() int {
	lay, ok := p.layout()
	if !ok {
		return 0
	}
	return int(lay.pkSize)
}

// PrivateKeySize returns len(k) + len(x) bytes.
func (p Parameters) PrivateKeySize() int {
	lay, ok := p.layout()
	if !ok {
		return 0
	}
	return int(lay.skSize)
}

// Security returns the security metadata for p, or a zero value for invalid parameters.
func (p Parameters) Security() pqc.Security {
	var cat pqc.Category
	var bits int
	switch p.id {
	case 1, 2:
		cat = pqc.Category1
		bits = 128
	case 3:
		cat = pqc.Category3
		bits = 192
	case 4:
		cat = pqc.Category5
		bits = 256
	default:
		return pqc.Security{}
	}
	return pqc.Security{
		Category:      cat,
		IND:           pqc.INDNone,
		Reject:        pqc.RejectExplicit,
		ClassicalBits: bits,
		ConstantTime:  false,
		FIPS:          pqc.FIPSNone,
		Status:        pqc.StatusExperimental,
		Assumptions:   pqc.AssumptionSymmetric,
		Attrs:         pqc.AttrEUFCMA,
	}
}

// SignatureSize returns the VOLEitH QuickSilver proof byte length.
func (p Parameters) SignatureSize() int {
	lay, ok := p.layout()
	if !ok {
		return 0
	}
	return int(lay.sigSize)
}

func hashMu(p Parameters, pkRaw []byte, ctxStr string, msg []byte) []byte {
	out := make([]byte, 2*p.voleCfg().Field.BytesLen())
	xof := sha3.NewSHAKE256()
	_, _ = xof.Write([]byte(domMu))
	_, _ = xof.Write([]byte{p.id, byte(len(ctxStr))}) //nolint:gosec // context validated <= 255
	_, _ = xof.Write([]byte(ctxStr))
	_, _ = xof.Write(pkRaw)
	_, _ = xof.Write(msg)
	_, _ = xof.Read(out)
	return out
}

// Support reports which key creation operations use the local implementation.
// It does not evaluate caller-supplied entropy or report FIPS approval.
func (p Parameters) Support(op pqc.Operation) pqc.OperationSupport {
	if !p.valid() {
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
	switch op {
	case pqc.OpGenerateKey, pqc.OpImportPublicKey, pqc.OpImportSeed:
		return policy.Allow(pqc.BackendLocal)
	default:
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
}

// PublicKey is an immutable FAEST AES-OWF public key (x || y).
type PublicKey struct {
	params Parameters
	raw    []byte
}

// ImportPublicKey parses a raw FAEST public key for p and copies its encoding.
func (p Parameters) ImportPublicKey(encoded []byte) (*PublicKey, error) {
	if !p.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	if len(encoded) != p.PublicKeySize() {
		return nil, pqc.ErrInvalidKey
	}
	return &PublicKey{params: p, raw: append([]byte(nil), encoded...)}, nil
}

// Parameters returns the public key parameter set.
func (pk *PublicKey) Parameters() Parameters {
	if pk == nil {
		return Parameters{}
	}
	return pk.params
}

// ExportRaw returns a caller-owned copy of the raw public key.
func (pk *PublicKey) ExportRaw() ([]byte, error) {
	if pk == nil || len(pk.raw) == 0 {
		return nil, pqc.ErrInvalidKey
	}
	return append([]byte(nil), pk.raw...), nil
}

// Support reports whether pk can export or verify using the local implementation.
func (pk *PublicKey) Support(op pqc.Operation) pqc.OperationSupport {
	if pk == nil || len(pk.raw) == 0 {
		return policy.Deny(pqc.ErrInvalidKey)
	}
	switch op {
	case pqc.OpExportRaw, pqc.OpVerify:
		return policy.Allow(pqc.BackendLocal)
	default:
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
}

// Equal reports whether x is the same public key.
func (pk *PublicKey) Equal(x crypto.PublicKey) bool {
	other, ok := x.(*PublicKey)
	if !ok || pk == nil || other == nil || !pk.params.valid() || pk.params != other.params || len(pk.raw) == 0 || len(other.raw) == 0 {
		return false
	}
	return subtle.ConstantTimeCompare(pk.raw, other.raw) == 1
}

// PrivateKey is a FAEST signing key. Use AsSigner to borrow it as a standard signer.
type PrivateKey struct {
	mu sync.RWMutex
	// +checklocks:mu
	destroyed bool
	params    Parameters
	pub       *PublicKey // zeroize:public
	// +checklocks:mu
	key []byte // AES key k
	// +checklocks:mu
	x []byte // OWF input block(s)
}

// GenerateKey generates a FAEST keypair with crypto/rand.
func GenerateKey(p Parameters) (*PrivateKey, error) {
	return generateKey(p, nil)
}

// GenerateKeyWithRNG generates a FAEST keypair with the required provider.
func GenerateKeyWithRNG(p Parameters, provider rng.Provider) (*PrivateKey, error) {
	if provider == nil {
		return nil, pqc.ErrInvalidInput
	}
	return generateKey(p, provider)
}

func generateKey(p Parameters, provider rng.Provider) (*PrivateKey, error) {
	if !p.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	raw := make([]byte, p.PrivateKeySize())
	defer subtleext.ClearBytes(raw[:])
	if err := sigapi.Fill(provider, raw[:]); err != nil {
		return nil, err
	}
	return p.ImportSeed(raw[:])
}

// ImportSeed constructs a FAEST key from the compact private encoding (k || x) for p.
func (p Parameters) ImportSeed(raw []byte) (*PrivateKey, error) {
	spec, ok := faestParamSpecForID(p.id)
	if !ok {
		return nil, pqc.ErrUnsupportedSuite
	}
	if !faestValidateKeyLengths(spec, p.PublicKeySize(), len(raw)) {
		return nil, pqc.ErrInvalidKey
	}
	if _, ksOK := faestCountKeyScheduleSBoxes(spec); !ksOK {
		return nil, pqc.ErrUnsupportedSuite
	}
	k := append([]byte(nil), raw[:p.keyBytes]...)
	x := append([]byte(nil), raw[p.keyBytes:]...)
	var y []byte
	var encOK bool
	secretmem.Do(func() {
		w, ksInvs, ksOK := expandPlainKeySchedule(p, k)
		defer subtleext.ClearBytes(w)
		defer subtleext.ClearBytes(ksInvs)
		if !ksOK {
			return
		}
		var encInvs []byte
		y, encInvs, encOK = encryptPlainBlocks(p, w, x)
		defer subtleext.ClearBytes(encInvs)
	})
	if !encOK || len(y) != p.blocks*faestBlockSize {
		subtleext.ClearBytes(k)
		subtleext.ClearBytes(x)
		return nil, pqc.ErrInvalidKey
	}
	pkRaw := append(append([]byte(nil), x...), y...)
	return &PrivateKey{
		params: p,
		pub:    &PublicKey{params: p, raw: pkRaw},
		key:    k,
		x:      x,
	}, nil
}

// Parameters returns the private key parameter set.
func (sk *PrivateKey) Parameters() Parameters {
	if sk == nil {
		return Parameters{}
	}
	return sk.params
}

// PublicKey returns the immutable verification key, even after Destroy.
func (sk *PrivateKey) PublicKey() *PublicKey {
	if sk == nil {
		return nil
	}
	return sk.pub
}

// Public returns the verification key as a crypto.PublicKey.
func (sk *PrivateKey) Public() crypto.PublicKey {
	if sk == nil || sk.pub == nil {
		return nil
	}
	return sk.pub
}

// SeedTo writes the compact FAEST private key (k || x) directly to dst.
// dst must be exactly Parameters().PrivateKeySize() bytes.
func (sk *PrivateKey) SeedTo(dst []byte) error {
	if sk == nil || !sk.params.valid() {
		return pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed {
		return pqc.ErrKeyDestroyed
	}
	if sk.pub == nil {
		return pqc.ErrInvalidKey
	}
	if len(dst) != sk.params.PrivateKeySize() {
		return pqc.ErrShortBuffer
	}
	n := copy(dst, sk.key)
	copy(dst[n:], sk.x)
	return nil
}

// ExportSeed returns a caller-owned copy of the compact FAEST key (k || x).
func (sk *PrivateKey) ExportSeed() ([]byte, error) {
	if sk == nil || !sk.params.valid() {
		return nil, pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed {
		return nil, pqc.ErrKeyDestroyed
	}
	if sk.pub == nil {
		return nil, pqc.ErrInvalidKey
	}
	out := make([]byte, 0, sk.params.PrivateKeySize())
	out = append(out, sk.key...)
	return append(out, sk.x...), nil
}

// Destroy erases the private key and prevents further signing or seed export.
func (sk *PrivateKey) Destroy() {
	if sk == nil {
		return
	}
	sk.mu.Lock()
	defer sk.mu.Unlock()
	if sk.destroyed || sk.pub == nil {
		return
	}
	pqc.ClearBytes(sk.key)
	pqc.ClearBytes(sk.x)
	sk.key = nil
	sk.x = nil
	sk.destroyed = true
}

func (sk *PrivateKey) sameParams(other *PrivateKey) bool {
	return sk != nil && other != nil && sk.params.valid() && sk.params == other.params
}

// Equal reports whether x is a live key with the same parameters and seed.
func (sk *PrivateKey) Equal(x crypto.PrivateKey) bool {
	other, ok := x.(*PrivateKey)
	if !ok || !sk.sameParams(other) {
		return false
	}
	if sk == other {
		sk.mu.RLock()
		alive := !sk.destroyed && sk.pub != nil
		sk.mu.RUnlock()
		return alive
	}
	a, errA := sk.ExportSeed()
	b, errB := other.ExportSeed()
	defer subtleext.ClearBytes(a)
	defer subtleext.ClearBytes(b)
	return errA == nil && errB == nil && len(a) > 0 && len(b) > 0 && subtle.ConstantTimeCompare(a, b) == 1
}

// Support reports availability of seed export and signing with default entropy.
func (sk *PrivateKey) Support(op pqc.Operation) pqc.OperationSupport {
	if err := sk.checkLive(); err != nil {
		return policy.Deny(err)
	}
	switch op {
	case pqc.OpExportSeed, pqc.OpSign, pqc.OpSignDeterministic:
		return policy.Allow(pqc.BackendLocal)
	default:
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
}

func (sk *PrivateKey) checkLive() error {
	if sk == nil || sk.pub == nil {
		return pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	return sk.checkLiveLocked()
}

// +checklocksread:sk.mu
func (sk *PrivateKey) checkLiveLocked() error {
	if sk.destroyed {
		return pqc.ErrKeyDestroyed
	}
	return nil
}

// Options configures a message signature. An empty context selects the default
// domain; RNG, if non-nil, replaces crypto/rand for this call only.
type Options struct {
	Context string
	RNG     rng.Provider
}

// Sign signs msg with crypto/rand and an empty context.
func (sk *PrivateKey) Sign(msg []byte) ([]byte, error) {
	return sk.SignWithOptions(msg, Options{})
}

// SignWithOptions signs msg in opts.Context, using opts.RNG if specified.
func (sk *PrivateKey) SignWithOptions(msg []byte, opts Options) ([]byte, error) {
	if err := sk.checkLive(); err != nil {
		return nil, err
	}
	if !validFAESTContextLen(len(opts.Context)) {
		return nil, pqc.ErrContextTooLong
	}
	var extra [32]byte
	defer subtleext.ClearBytes(extra[:])
	if err := sigapi.Fill(opts.RNG, extra[:]); err != nil {
		return nil, err
	}
	return sk.signCore(msg, opts.Context, &extra)
}

// SignDeterministic signs msg without using an entropy source.
func (sk *PrivateKey) SignDeterministic(msg []byte) ([]byte, error) {
	return sk.SignDeterministicWithOptions(msg, Options{})
}

// SignDeterministicWithOptions signs msg in opts.Context without using entropy.
// opts.RNG must be nil.
func (sk *PrivateKey) SignDeterministicWithOptions(msg []byte, opts Options) ([]byte, error) {
	if opts.RNG != nil {
		return nil, pqc.ErrInvalidInput
	}
	if !validFAESTContextLen(len(opts.Context)) {
		return nil, pqc.ErrContextTooLong
	}
	return sk.signCore(msg, opts.Context, nil)
}

// AsSigner borrows sk as a crypto.MessageSigner. FAEST does not support prehashing.
func (sk *PrivateKey) AsSigner() crypto.MessageSigner {
	return signadapter.New(sk.Public, sk.signAdapter, sk.signAdapter)
}

func (sk *PrivateKey) signAdapter(_ io.Reader, msg []byte, opts crypto.SignerOpts) ([]byte, error) {
	ctx, err := sigapi.Context(opts)
	if err != nil {
		return nil, err
	}
	return sk.SignWithOptions(msg, Options{Context: ctx})
}

func (sk *PrivateKey) signCore(msg []byte, ctxStr string, extraInput *[32]byte) ([]byte, error) {
	if sk == nil || sk.pub == nil {
		return nil, pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if err := sk.checkLiveLocked(); err != nil {
		return nil, err
	}
	var extra [32]byte
	if extraInput != nil {
		extra = *extraInput
	}
	defer subtleext.ClearBytes(extra[:])
	p := sk.params
	key, xIn := sk.key, sk.x
	pubRaw := sk.pub.raw
	vc := p.voleCfg()
	var proof []byte
	var signOK bool
	secretmem.Do(func() {
		mu := hashMu(p, pubRaw, ctxStr, msg)
		rho := deriveFAESTRho(p.id, key, mu, extra[:])
		defer subtleext.ClearBytes(rho)
		witness, y, okW := computeAESWitness(p, key, xIn)
		defer subtleext.ClearBytes(witness)
		if !okW {
			return
		}
		in := voleith.ProveInput{Mu: mu, Rho: rho, Witness: witness}
		evalOK := false
		proof = voleith.Prove(vc, in, func(ps *voleith.ProverState) {
			cr := &circuitRunner{p: p, field: vc.Field, prover: ps}
			evalOK = cr.evalAESCircuit(xIn, y)
			if !evalOK {
				ps.MarkFailed()
			}
		})
		signOK = evalOK && len(proof) == p.SignatureSize()
		subtleext.ClearBytes(extra[:])
	})
	if !signOK {
		return nil, pqc.ErrInvalidSignature
	}
	return proof, nil
}

func deriveFAESTRho(paramID uint8, key, mu, extra []byte) []byte {
	rho := make([]byte, 32)
	xof := sha3.NewSHAKE256()
	_, _ = xof.Write([]byte(domRho))
	_, _ = xof.Write([]byte{paramID})
	_, _ = xof.Write(key)
	_, _ = xof.Write(mu)
	_, _ = xof.Write(extra)
	_, _ = xof.Read(rho)
	return rho
}

// Verify checks a FAEST VOLEitH signature against msg with an empty context.
func (pk *PublicKey) Verify(msg, sig []byte) error {
	return pk.VerifyContext(msg, sig, "")
}

// VerifyContext verifies sig against msg and the exact context used when signing.
func (pk *PublicKey) VerifyContext(msg, sig []byte, ctxStr string) error {
	if pk == nil || len(pk.raw) == 0 {
		return pqc.ErrInvalidKey
	}
	if !validFAESTContextLen(len(ctxStr)) {
		return pqc.ErrContextTooLong
	}
	p := pk.params
	spec, ok := faestParamSpecForID(p.id)
	if !ok || !faestValidateSigLen(spec, len(sig)) {
		return pqc.ErrInvalidSignature
	}
	xLen := p.blocks * faestBlockSize
	x, y := pk.raw[:xLen], pk.raw[xLen:]
	mu := hashMu(p, pk.raw, ctxStr, msg)
	vc := p.voleCfg()
	evalOK := false
	verified := voleith.Verify(vc, mu, sig, func(vs *voleith.VerifierState) {
		cr := &circuitRunner{p: p, field: vc.Field, verif: vs, delta: vs.Delta}
		evalOK = cr.evalAESCircuit(x, y)
		if !evalOK {
			vs.MarkFailed()
		}
	})
	if !verified || !evalOK {
		return pqc.ErrInvalidSignature
	}
	return nil
}
