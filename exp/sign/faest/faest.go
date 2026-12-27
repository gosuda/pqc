// Package faest implements an experimental clean-room v0 track of NIST Round 3
// FAEST v2 signatures based on the AES one-way function and VOLE-in-the-Head
// QuickSilver ZK proofs.
//
// This package lives in the permanently v0 experimental module. It is NOT constant-time
// and sits outside L0-L3 formal verification and Binsec/Rel audits.
package faest

import (
	"crypto"
	"crypto/aes"
	"crypto/rand"
	"crypto/sha3"
	"crypto/subtle"
	"io"
	"runtime"
	"sync"

	"gosuda.org/pqc"
	"gosuda.org/pqc/exp/internal/voleith"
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

func (p Parameters) valid() bool { return p.id >= 1 && p.id <= 4 }
func (p Parameters) String() string {
	if !p.valid() {
		return "faest-invalid"
	}
	return p.name
}

// PublicKeySize returns len(x) + len(y) = 2 * blocks * 16 bytes.
func (p Parameters) PublicKeySize() int {
	if !p.valid() {
		return 0
	}
	return 2 * p.blocks * 16
}

// PrivateKeySize returns len(k) + len(x) bytes.
func (p Parameters) PrivateKeySize() int {
	if !p.valid() {
		return 0
	}
	return p.keyBytes + p.blocks*16
}

// SignatureSize returns the VOLEitH QuickSilver proof byte length.
func (p Parameters) SignatureSize() int {
	if !p.valid() {
		return 0
	}
	return p.voleCfg().ProofSize()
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

func resolveSignOptions(o *pqc.SignOptions) (string, error) {
	if o == nil {
		return "", nil
	}
	ph, err := o.Validate()
	if err != nil {
		return "", err
	}
	if o.ExternalMu || ph != pqc.PreHashNone || o.Hash != 0 {
		return "", pqc.ErrInvalidInput
	}
	return o.Context, nil
}

// PublicKey is an immutable FAEST AES-OWF public key (x || y).
type PublicKey struct {
	params Parameters
	raw    []byte
}

func NewPublicKey(p Parameters, encoded []byte) (*PublicKey, error) {
	if !p.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	if len(encoded) != p.PublicKeySize() {
		return nil, pqc.ErrInvalidKey
	}
	return &PublicKey{params: p, raw: append([]byte(nil), encoded...)}, nil
}

func (pk *PublicKey) Parameters() Parameters {
	if pk == nil {
		return Parameters{}
	}
	return pk.params
}

func (pk *PublicKey) Bytes() []byte {
	if pk == nil || !pk.params.valid() || len(pk.raw) == 0 {
		return nil
	}
	return append([]byte(nil), pk.raw...)
}

func (pk *PublicKey) Equal(x crypto.PublicKey) bool {
	other, ok := x.(*PublicKey)
	if !ok || pk == nil || other == nil || !pk.params.valid() || pk.params != other.params || len(pk.raw) == 0 || len(other.raw) == 0 {
		return false
	}
	return subtle.ConstantTimeCompare(pk.raw, other.raw) == 1
}

// PrivateKey is a FAEST AES-OWF signing key implementing crypto.Signer and crypto.MessageSigner.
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

func GenerateKey(p Parameters) (*PrivateKey, error) {
	if !p.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	raw := make([]byte, p.PrivateKeySize())
	if _, err := rand.Read(raw); err != nil {
		return nil, err
	}
	defer clearBytes(raw)
	return NewPrivateKey(p, raw)
}

func NewPrivateKey(p Parameters, raw []byte) (*PrivateKey, error) {
	if !p.valid() {
		return nil, pqc.ErrUnsupportedSuite
	}
	if len(raw) != p.PrivateKeySize() {
		return nil, pqc.ErrInvalidKey
	}
	k := append([]byte(nil), raw[:p.keyBytes]...)
	x := append([]byte(nil), raw[p.keyBytes:]...)
	blk, err := aes.NewCipher(k)
	if err != nil {
		clearBytes(k)
		return nil, pqc.ErrInvalidKey
	}
	y := make([]byte, p.blocks*16)
	for i := range p.blocks {
		blk.Encrypt(y[i*16:(i+1)*16], x[i*16:(i+1)*16])
	}
	pkRaw := append(append([]byte(nil), x...), y...)
	return &PrivateKey{
		params: p,
		pub:    &PublicKey{params: p, raw: pkRaw},
		key:    k,
		x:      x,
	}, nil
}

func (sk *PrivateKey) Parameters() Parameters {
	if sk == nil {
		return Parameters{}
	}
	return sk.params
}

func (sk *PrivateKey) PublicKey() *PublicKey {
	if sk == nil {
		return nil
	}
	return sk.pub
}

func (sk *PrivateKey) Public() crypto.PublicKey {
	if sk == nil || sk.pub == nil {
		return nil
	}
	return sk.pub
}

// Seed returns a fresh copy of the raw FAEST private key (k || x).
func (sk *PrivateKey) Seed() ([]byte, error) {
	return sk.Bytes()
}

// SeedTo writes the raw FAEST private key (k || x) into dst without allocating.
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

// Bytes returns a fresh copy of the raw FAEST private key (k || x).
func (sk *PrivateKey) Bytes() ([]byte, error) {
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
	a, errA := sk.Bytes()
	b, errB := other.Bytes()
	defer clearBytes(a)
	defer clearBytes(b)
	return errA == nil && errB == nil && len(a) > 0 && len(b) > 0 && subtle.ConstantTimeCompare(a, b) == 1
}

func (sk *PrivateKey) Sign(r io.Reader, msg []byte, opts crypto.SignerOpts) ([]byte, error) {
	return sk.signCore(r, msg, opts, false)
}

func (sk *PrivateKey) SignMessage(r io.Reader, msg []byte, opts crypto.SignerOpts) ([]byte, error) {
	return sk.signCore(r, msg, opts, false)
}

func (sk *PrivateKey) SignDeterministic(msg []byte, opts crypto.SignerOpts) ([]byte, error) {
	return sk.signCore(nil, msg, opts, true)
}

func (sk *PrivateKey) signCore(r io.Reader, msg []byte, opts crypto.SignerOpts, deterministic bool) ([]byte, error) {
	if sk == nil || !sk.params.valid() {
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
	if sk.pub == nil {
		return nil, pqc.ErrInvalidKey
	}
	mu := hashMu(sk.params, sk.pub.raw, ctxStr, msg)
	rho, err := sk.deriveRhoLocked(r, mu, deterministic)
	if err != nil {
		return nil, err
	}
	defer clearBytes(rho)

	xIn := sk.x
	witness, y := computeAESWitness(sk.params, sk.key, xIn)
	defer clearBytes(witness)
	vc := sk.params.voleCfg()
	in := voleith.ProveInput{Mu: mu, Rho: rho, Witness: witness}
	proof := voleith.Prove(vc, in, func(ps *voleith.ProverState) {
		cr := &circuitRunner{p: sk.params, field: vc.Field, prover: ps}
		cr.evalAESCircuit(xIn, y)
	})
	return proof, nil
}

// +checklocksread:sk.mu
func (sk *PrivateKey) deriveRhoLocked(r io.Reader, mu []byte, deterministic bool) ([]byte, error) {
	var extra [32]byte
	if !deterministic {
		if r == nil {
			r = rand.Reader
		}
		if _, err := io.ReadFull(r, extra[:]); err != nil {
			return nil, err
		}
	}
	rho := make([]byte, 32)
	xof := sha3.NewSHAKE256()
	_, _ = xof.Write([]byte(domRho))
	_, _ = xof.Write([]byte{sk.params.id})
	_, _ = xof.Write(sk.key)
	_, _ = xof.Write(mu)
	_, _ = xof.Write(extra[:])
	_, _ = xof.Read(rho)
	clearBytes(extra[:])
	return rho, nil
}

// Verify checks a FAEST VOLEitH signature against pk, msg, and optional context.
func Verify(pk *PublicKey, msg, sig []byte, opts *pqc.SignOptions) error {
	if pk == nil || !pk.params.valid() || len(pk.raw) == 0 {
		return pqc.ErrInvalidKey
	}
	ctxStr, err := resolveContext(opts)
	if err != nil {
		return err
	}
	p := pk.params
	if len(sig) != p.SignatureSize() {
		return pqc.ErrInvalidSignature
	}
	xLen := p.blocks * 16
	x, y := pk.raw[:xLen], pk.raw[xLen:]
	mu := hashMu(p, pk.raw, ctxStr, msg)
	vc := p.voleCfg()
	ok := voleith.Verify(vc, mu, sig, func(vs *voleith.VerifierState) {
		cr := &circuitRunner{p: p, field: vc.Field, verif: vs, delta: vs.Delta}
		cr.evalAESCircuit(x, y)
	})
	if !ok {
		return pqc.ErrInvalidSignature
	}
	return nil
}

//go:noinline
func clearBytes(b []byte) {
	clear(b)
	runtime.KeepAlive(b)
}
