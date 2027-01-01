// Package lms implements RFC 8554 LMS and HSS stateful signatures (NIST SP 800-208).
// Private keys are bound to an atomic StateStore and use authenticated sealed key blobs.
package lms

import (
	"context"
	"crypto"
	"crypto/rand"
	"crypto/subtle"
	"encoding/binary"
	"io"
	"os"
	"sync"
	"time"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/entropy"
	"gosuda.org/pqc/internal/keccak"
	"gosuda.org/pqc/internal/policy"
	"gosuda.org/pqc/internal/secretmem"
	"gosuda.org/pqc/internal/signadapter"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/rng"
	"gosuda.org/pqc/sign/stateful"
	"gosuda.org/pqc/sign/stateful/internal/statecore"
)

const defaultSignTimeout = 30 * time.Second

// PublicKey is an immutable RFC 8554 LMS/HSS verification key.
type PublicKey struct {
	params Parameters
	raw    []byte
	ok     bool
}

// ImportPublicKey parses an RFC 8554 LMS/HSS public key.
func (params Parameters) ImportPublicKey(encoding []byte) (*PublicKey, error) {
	if !params.valid() {
		return nil, pqc.ErrInvalidInput
	}
	if len(encoding) != params.PublicKeySize() {
		return nil, pqc.ErrInvalidKey
	}
	rem := encoding
	if params.levels > 1 {
		if len(rem) < 4 || int(binary.BigEndian.Uint32(rem[0:4])) != params.levels {
			return nil, pqc.ErrInvalidKey
		}
		rem = rem[4:]
	}
	if len(rem) < 8 ||
		LMSType(binary.BigEndian.Uint32(rem[0:4])) != params.lmsType ||
		LMOTSType(binary.BigEndian.Uint32(rem[4:8])) != params.otsType {
		return nil, pqc.ErrInvalidKey
	}
	cp := make([]byte, len(encoding))
	copy(cp, encoding)
	return &PublicKey{params: params, raw: cp, ok: true}, nil
}

// Parameters returns the parameter set of pk.
func (pk *PublicKey) Parameters() Parameters {
	if pk == nil {
		return Parameters{}
	}
	return pk.params
}

// ExportRaw returns a fresh copy of the RFC 8554 public key encoding.
func (pk *PublicKey) ExportRaw() ([]byte, error) {
	if pk == nil || !pk.ok {
		return nil, pqc.ErrInvalidKey
	}
	return append([]byte(nil), pk.raw...), nil
}

// Equal reports whether pk and x represent the same public key.
func (pk *PublicKey) Equal(x crypto.PublicKey) bool {
	other, ok := x.(*PublicKey)
	if !ok || pk == nil || other == nil || !pk.ok || !other.ok || pk.params.paramID() != other.params.paramID() {
		return false
	}
	return subtle.ConstantTimeCompare(pk.raw, other.raw) == 1
}

// PrivateKey is an LMS/HSS signer bound to an atomic StateStore. It must not be copied.
type PrivateKey struct {
	mu sync.RWMutex
	// +checklocks:mu
	destroyed bool
	params    Parameters
	keyID     [32]byte // zeroize:public
	// +checklocks:mu
	createdPID int64
	store      stateful.StateStore
	// +checklocks:mu
	leaseID [16]byte
	// +checklocks:mu
	rootSeed [32]byte
	// +checklocks:mu
	rootI [idSize]byte
	// +checklocks:mu
	rootTree []byte
	pub      *PublicKey
}

type subtreeLoc struct {
	level   uint32
	treeIdx uint64
}

func deriveSubtreeMaterial(p Parameters, rootSeed, rootI []byte, loc subtreeLoc) (subI [idSize]byte, subSeed [32]byte) {
	m := p.m
	if m <= 0 || m > 32 || len(rootI) < idSize || len(rootSeed) < m {
		return subI, subSeed
	}
	if loc.level == 0 {
		copy(subI[:], rootI[:idSize])
		copy(subSeed[:m], rootSeed[:m])
		return subI, subSeed
	}
	xof := keccak.NewSHAKE256()
	xof.Write([]byte("gosuda.pqc.hss.subtree.v1"))
	var lv [4]byte
	var idx [8]byte
	binary.BigEndian.PutUint32(lv[:], uint32(loc.level&0xFF))
	binary.BigEndian.PutUint64(idx[:], loc.treeIdx)
	xof.Write(lv[:])
	xof.Write(idx[:])
	xof.Write(rootI[:idSize])
	xof.Write(rootSeed[:m])
	xof.Read(subI[:])
	xof.Read(subSeed[:m])
	xof.Zeroize()
	return subI, subSeed
}

//go:noinline
func packSinglePK(p Parameters, id, root []byte) []byte {
	m := p.m
	if m <= 0 || m > 32 || len(id) < idSize || len(root) < m {
		return nil
	}
	out := make([]byte, 24+m)
	binary.BigEndian.PutUint32(out[0:4], uint32(p.lmsType))
	binary.BigEndian.PutUint32(out[4:8], uint32(p.otsType))
	copy(out[8:24], id[:idSize])
	copy(out[24:24+m], root[:m])
	return out
}

func buildPublicKey(p Parameters, rootI, rootTree []byte) *PublicKey {
	single := packSinglePK(p, rootI, nodeSlice(rootTree, 1, p.m))
	if single == nil {
		return nil
	}
	if p.levels == 1 {
		return &PublicKey{params: p, raw: single, ok: true}
	}
	full := make([]byte, 4+len(single))
	binary.BigEndian.PutUint32(full[0:4], uint32(p.levels&0xFF))
	copy(full[4:], single)
	return &PublicKey{params: p, raw: full, ok: true}
}

func computeKeyID(p Parameters, pubRaw []byte) [32]byte {
	h := keccak.NewSHA3256()
	h.Write([]byte("gosuda.pqc.lms.keyid.v1"))
	var pid [4]byte
	binary.BigEndian.PutUint32(pid[:], p.paramID())
	h.Write(pid[:])
	h.Write(pubRaw)
	var out [32]byte
	h.Read(out[:])
	h.Zeroize()
	return out
}

func buildRootTreeAndPub(params Parameters, rootI, rootSeed []byte) ([]byte, *PublicKey, bool) {
	rootTree, okTree := buildMerkleTree(params, rootI, rootSeed)
	if !okTree {
		return nil, nil, false
	}
	pub := buildPublicKey(params, rootI, rootTree)
	if pub == nil {
		subtleext.ClearBytes(rootTree)
		return nil, nil, false
	}
	return rootTree, pub, true
}

type keygenRequest struct {
	params  Parameters
	store   stateful.StateStore
	wrapKey []byte
}

// GenerateKey generates an LMS/HSS key with crypto/rand and initializes its
// index range in store. It returns the GPQS blob and a live signer.
func GenerateKey(ctx context.Context, params Parameters, store stateful.StateStore, wrapKey []byte) ([]byte, *PrivateKey, error) {
	req := keygenRequest{params: params, store: store, wrapKey: wrapKey}
	return req.generate(ctx, nil, false)
}

// GenerateKeyWithRNG is GenerateKey with a required provider for key material.
// The store lease and GPQS nonce still use their usual randomness sources.
func (params Parameters) GenerateKeyWithRNG(ctx context.Context, store stateful.StateStore, wrapKey []byte, provider rng.Provider) ([]byte, *PrivateKey, error) {
	req := keygenRequest{params: params, store: store, wrapKey: wrapKey}
	return req.generate(ctx, provider, true)
}

func (r keygenRequest) generate(ctx context.Context, provider rng.Provider, external bool) ([]byte, *PrivateKey, error) {
	store := r.store
	if store == nil || policy.IsNil(store) {
		return nil, nil, pqc.ErrInvalidInput
	}
	var plain [idSize + 32]byte
	defer subtleext.ClearBytes(plain[:])
	if err := r.fill(ctx, provider, external, &plain); err != nil {
		return nil, nil, err
	}
	prepared, err := r.seal(&plain)
	if err != nil {
		return nil, nil, err
	}
	if err := store.Init(ctx, prepared.keyID, 0, r.params.MaxSignatures()); err != nil {
		subtleext.ClearBytes(prepared.tree)
		return nil, nil, err
	}
	lease, _, err := store.AcquireLease(ctx, prepared.keyID, time.Hour)
	if err != nil {
		subtleext.ClearBytes(prepared.tree)
		return nil, nil, err
	}
	return prepared.blob, &PrivateKey{
		params: r.params, keyID: prepared.keyID, createdPID: int64(os.Getpid()),
		store: store, leaseID: lease, pub: prepared.pub, rootTree: prepared.tree,
		rootI: [idSize]byte(plain[:idSize]), rootSeed: [32]byte(plain[idSize:]),
	}, nil
}

func (r keygenRequest) fill(ctx context.Context, provider rng.Provider, external bool, plain *[idSize + 32]byte) error {
	if !r.params.valid() || len(r.wrapKey) != stateful.WrapKeySize || ctx == nil {
		return pqc.ErrInvalidInput
	}
	if err := statecore.PrivateOperation(); err != nil {
		return err
	}
	if err := ctx.Err(); err != nil {
		return err
	}
	material := plain[:idSize+r.params.m]
	if external {
		return entropy.Fill(provider, material)
	}
	_, _ = rand.Read(material)
	return nil
}

type sealedKey struct {
	blob  []byte
	tree  []byte
	pub   *PublicKey
	keyID [32]byte
}

func (r keygenRequest) seal(plain *[idSize + 32]byte) (sealedKey, error) {
	params := r.params
	var rootTree []byte
	var pub *PublicKey
	var okTree bool
	secretmem.Do(func() {
		rootTree, pub, okTree = buildRootTreeAndPub(params, plain[:idSize], plain[idSize:])
	})
	if !okTree {
		return sealedKey{}, pqc.ErrInvalidInput
	}
	keyID := computeKeyID(params, pub.raw)

	hdr := statecore.BlobHeader{SchemeID: statecore.SchemeLMS, ParamID: params.paramID(), KeyID: keyID}
	var blob []byte
	var sealErr error
	secretmem.Do(func() {
		blob, sealErr = statecore.SealKeyBlob(r.wrapKey, hdr, plain[:idSize+params.m])
	})
	if sealErr != nil {
		subtleext.ClearBytes(rootTree)
		return sealedKey{}, sealErr
	}
	return sealedKey{blob: blob, tree: rootTree, pub: pub, keyID: keyID}, nil
}

func lookupOpenParams(paramID uint32, plainLen int) (Parameters, bool) {
	params, ok := lookupParamsByID(paramID)
	m := params.m
	if !ok || m <= 0 || m > 32 || plainLen != idSize+m {
		return Parameters{}, false
	}
	return params, true
}

func unpackLMSKeyMaterial(plain []byte, rootI *[idSize]byte, rootSeed *[32]byte, m int) bool {
	id, seed, ok := takeBytes(plain, idSize)
	if !ok || m <= 0 || m > 32 || len(seed) != m {
		return false
	}
	copy(rootI[:], id)
	copy(rootSeed[:m], seed)
	return true
}

// OpenPrivateKey decrypts sealedBlob, verifies keyID already exists in store (failing with
// pqc.ErrStateNotFound if absent rather than resetting to 0), and acquires a fresh fencing lease.
func OpenPrivateKey(ctx context.Context, sealedBlob []byte, store stateful.StateStore, wrapKey []byte) (*PrivateKey, error) {
	if policy.IsNil(store) || ctx == nil {
		return nil, pqc.ErrInvalidInput
	}
	var paramID uint32
	var keyID [32]byte
	var plain []byte
	var err error
	secretmem.Do(func() {
		paramID, keyID, plain, err = statecore.OpenKeyBlob(sealedBlob, wrapKey, statecore.SchemeLMS)
	})
	if err != nil {
		return nil, err
	}
	defer subtleext.ClearBytes(plain)

	params, ok := lookupOpenParams(paramID, len(plain))
	if !ok {
		return nil, pqc.ErrInvalidKey
	}
	if _, _, err := store.Current(ctx, keyID); err != nil {
		return nil, err
	}
	leaseID, _, err := store.AcquireLease(ctx, keyID, time.Hour)
	if err != nil {
		return nil, err
	}

	var rootI [idSize]byte
	var rootSeed [32]byte
	defer subtleext.Clear32(&rootSeed)
	var rootTree []byte
	var pub *PublicKey
	var okTree bool
	secretmem.Do(func() {
		if !unpackLMSKeyMaterial(plain, &rootI, &rootSeed, params.m) {
			return
		}
		rootTree, pub, okTree = buildRootTreeAndPub(params, rootI[:], rootSeed[:])
	})
	if !okTree {
		return nil, pqc.ErrInvalidKey
	}

	return &PrivateKey{
		params: params, keyID: keyID, createdPID: int64(os.Getpid()),
		store: store, leaseID: leaseID, rootSeed: rootSeed, rootI: rootI, rootTree: rootTree, pub: pub,
	}, nil
}

// Parameters returns the parameter set of sk.
func (sk *PrivateKey) Parameters() Parameters {
	if sk == nil {
		return Parameters{}
	}
	return sk.params
}

// PublicKey returns the immutable verification key corresponding to sk.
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

// KeyID returns the 32-byte StateStore key identifier bound to sk.
func (sk *PrivateKey) KeyID() [32]byte {
	if sk == nil {
		return [32]byte{}
	}
	return sk.keyID
}

// Remaining returns the number of remaining unreserved OTS leaf signatures in store.
func (sk *PrivateKey) Remaining(ctx context.Context) (uint64, error) {
	if sk == nil {
		return 0, pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	destroyed := sk.destroyed
	store := sk.store
	keyID := sk.keyID
	sk.mu.RUnlock()
	if destroyed {
		return 0, pqc.ErrKeyDestroyed
	}
	if store == nil {
		return 0, pqc.ErrInvalidKey
	}
	ni, mi, err := store.Current(ctx, keyID)
	if err != nil {
		return 0, err
	}
	if ni >= mi {
		return 0, nil
	}
	return mi - ni, nil
}

// RenewLease extends the active fencing lease via stateful.LeaseRenewer when supported by store.
func (sk *PrivateKey) RenewLease(ctx context.Context, ttl time.Duration) (uint64, error) {
	lease, err := sk.activeLease()
	if err != nil {
		return 0, err
	}
	renewer, ok := sk.store.(stateful.LeaseRenewer)
	if !ok {
		return 0, stateful.ErrLeaseRenewalUnsupported
	}
	return renewer.RenewLease(ctx, sk.keyID, lease, ttl)
}

type lmsEqualSnap struct {
	paramID uint32
	keyID   [32]byte
	seed    [32]byte
	ok      bool
}

func equalLMSSnaps(a, b *lmsEqualSnap) bool {
	return a.ok && b.ok && a.paramID == b.paramID &&
		subtleext.Equal32(&a.keyID, &b.keyID) == 1 &&
		subtleext.Equal32(&a.seed, &b.seed) == 1
}

func (sk *PrivateKey) isAlive() bool {
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	return !sk.destroyed && sk.pub != nil
}

// Equal reports whether x is an *lms.PrivateKey referencing the same live key material.
func (sk *PrivateKey) Equal(x crypto.PrivateKey) bool {
	other, ok := x.(*PrivateKey)
	if !ok || sk == nil || other == nil {
		return false
	}
	if sk == other {
		return sk.isAlive()
	}
	a := sk.snapshotEqual()
	b := other.snapshotEqual()
	eq := equalLMSSnaps(&a, &b)
	subtleext.Clear32(&a.seed)
	subtleext.Clear32(&b.seed)
	return eq
}

func (sk *PrivateKey) snapshotEqual() lmsEqualSnap {
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed || sk.pub == nil {
		return lmsEqualSnap{}
	}
	return lmsEqualSnap{paramID: sk.params.paramID(), keyID: sk.keyID, seed: sk.rootSeed, ok: true}
}

func validateSignerOpts(opts crypto.SignerOpts) error {
	switch o := opts.(type) {
	case nil:
		return nil
	case *pqc.SignOptions:
		return validatePQCSignOptions(o)
	case crypto.Hash:
		if o != 0 {
			return pqc.ErrInvalidInput
		}
		return nil
	default:
		return pqc.ErrInvalidInput
	}
}

func validatePQCSignOptions(o *pqc.SignOptions) error {
	if o == nil {
		return nil
	}
	ph, err := o.Validate()
	if err != nil {
		return err
	}
	if o.Hash != 0 || o.Context != "" || o.ExternalMu || ph != pqc.PreHashNone {
		return pqc.ErrInvalidInput
	}
	return nil
}

// AsSigner returns a borrowed standard signer for raw messages. It supports
// neither prehash options nor a caller-supplied random reader.
func (sk *PrivateKey) AsSigner() crypto.MessageSigner {
	return signadapter.New(sk.Public, sk.signAdapter, sk.signAdapter)
}

func (sk *PrivateKey) signAdapter(_ io.Reader, msg []byte, opts crypto.SignerOpts) ([]byte, error) {
	if err := validateSignerOpts(opts); err != nil {
		return nil, err
	}
	return sk.Sign(msg)
}

// Options configures LMS signing. A nil RNG uses crypto/rand.
type Options struct {
	RNG rng.Provider
}

// Sign reserves an OTS index and signs msg using a bounded default timeout.
func (sk *PrivateKey) Sign(msg []byte) ([]byte, error) {
	return sk.SignWithOptions(msg, Options{})
}

// SignWithOptions signs msg with opts and a bounded default timeout.
func (sk *PrivateKey) SignWithOptions(msg []byte, opts Options) ([]byte, error) {
	ctx, cancel := context.WithTimeout(context.Background(), defaultSignTimeout)
	defer cancel()
	return sk.SignContextWithOptions(ctx, msg, opts)
}

// SignContext passes ctx to the store when reserving an OTS index for msg.
// Once reserved, the index is spent even if signing cannot complete.
func (sk *PrivateKey) SignContext(ctx context.Context, msg []byte) ([]byte, error) {
	return sk.SignContextWithOptions(ctx, msg, Options{})
}

// SignContextWithOptions signs msg with opts, passing ctx to the store. A
// provider error is returned before any index is reserved.
func (sk *PrivateKey) SignContextWithOptions(ctx context.Context, msg []byte, opts Options) ([]byte, error) {
	if ctx == nil {
		return nil, pqc.ErrInvalidInput
	}
	var challenge [32]byte
	defer subtleext.Clear32(&challenge)
	if opts.RNG != nil {
		if _, err := sk.activeLease(); err != nil {
			return nil, err
		}
		if err := ctx.Err(); err != nil {
			return nil, err
		}
		if err := entropy.Fill(opts.RNG, challenge[:sk.params.m]); err != nil {
			return nil, err
		}
	}
	return sk.reserveAndSign(ctx, &challenge, msg, opts.RNG == nil)
}

func (sk *PrivateKey) reserveAndSign(ctx context.Context, challenge *[32]byte, msg []byte, needsRandom bool) ([]byte, error) {
	lease, err := sk.activeLease()
	if err != nil {
		return nil, err
	}
	if err := ctx.Err(); err != nil {
		return nil, err
	}
	res, err := sk.store.Reserve(ctx, sk.keyID, lease, 1)
	if err != nil {
		return nil, err
	}
	if res.Count != 1 || res.Start >= sk.params.MaxSignatures() {
		return nil, pqc.ErrStateExhausted
	}
	c := challenge[:sk.params.m]
	if needsRandom {
		_, _ = rand.Read(c)
	}
	return sk.signReserved(res.Start, [2][]byte{c, msg})
}

func (sk *PrivateKey) signReserved(index uint64, input [2][]byte) ([]byte, error) {
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed {
		return nil, pqc.ErrKeyDestroyed
	}
	rootMat := treeMat{id: sk.rootI[:], seed: sk.rootSeed[:], tree: sk.rootTree}
	params := sk.params
	var sig []byte
	var err error
	secretmem.Do(func() {
		sig, err = signAtIndex(params, rootMat, index, input)
	})
	return sig, err
}

func clearTreeMat(mat treeMat, owned bool) {
	if owned {
		subtleext.ClearBytes(mat.seed)
		subtleext.ClearBytes(mat.tree)
	}
}

func buildChildSubtree(p Parameters, rootMat treeMat, lv int, childTreeIdx uint64) (treeMat, []byte, bool) {
	m := p.m
	if m <= 0 || m > 32 {
		return treeMat{}, nil, false
	}
	childI, childSeed := deriveSubtreeMaterial(p, rootMat.seed, rootMat.id, subtreeLoc{level: uint32((lv + 1) & 0xFF), treeIdx: childTreeIdx})
	defer subtleext.Clear32(&childSeed)
	childTree, okTree := buildMerkleTree(p, childI[:], childSeed[:m])
	if !okTree {
		return treeMat{}, nil, false
	}
	childPK := packSinglePK(p, childI[:], nodeSlice(childTree, 1, m))
	if childPK == nil {
		subtleext.ClearBytes(childTree)
		return treeMat{}, nil, false
	}
	childSeedCopy := make([]byte, m)
	copy(childSeedCopy, childSeed[:m])
	return treeMat{id: childI[:], seed: childSeedCopy, tree: childTree}, childPK, true
}

func signAtIndex(p Parameters, rootMat treeMat, globalIdx uint64, input [2][]byte) ([]byte, error) {
	m := p.m
	if m <= 0 || m > 32 || len(rootMat.seed) < m {
		return nil, pqc.ErrInvalidKey
	}
	rootMat.seed = rootMat.seed[:m]
	if p.levels == 1 {
		sig, ok := signSingleTree(p, rootMat, uint32(globalIdx&0xFFFFFFFF), input)
		if !ok {
			return nil, pqc.ErrInvalidKey
		}
		return sig, nil
	}
	return signHSSAtIndex(p, rootMat, globalIdx, input)
}

func signHSSAtIndex(p Parameters, rootMat treeMat, globalIdx uint64, cRandMsg [2][]byte) ([]byte, error) {
	m := p.m
	if m <= 0 || m > 32 {
		return nil, pqc.ErrInvalidKey
	}
	out := make([]byte, 0, p.SignatureSize())
	var nspk [4]byte
	binary.BigEndian.PutUint32(nspk[:], uint32((p.levels-1)&0xFF))
	out = append(out, nspk[:]...)

	perTreeMask := (uint64(1) << uint8(p.h&31)) - 1
	parent := rootMat
	parentOwned := false
	for lv := range p.levels - 1 {
		shift := uint8(((p.levels - 1 - lv) * p.h) & 63)
		q := uint32(((globalIdx >> shift) & perTreeMask) & 0xFFFFFFFF)
		childTreeIdx := globalIdx >> shift
		child, childPK, okChild := buildChildSubtree(p, rootMat, lv, childTreeIdx)
		if !okChild {
			clearTreeMat(parent, parentOwned)
			subtleext.ClearBytes(out)
			return nil, pqc.ErrInvalidKey
		}
		var subC [32]byte
		deriveSubtreeRand(p, subC[:m], parent.seed, subtreeLoc{level: uint32(lv & 0xFF), treeIdx: childTreeIdx})
		sigLv, okSig := signSingleTree(p, parent, q, [2][]byte{subC[:m], childPK})
		subtleext.Clear32(&subC)
		clearTreeMat(parent, parentOwned)
		if !okSig {
			clearTreeMat(child, true)
			subtleext.ClearBytes(out)
			return nil, pqc.ErrInvalidKey
		}
		out = append(out, sigLv...)
		out = append(out, childPK...)
		parent = child
		parentOwned = true
	}
	leafQ := uint32((globalIdx & perTreeMask) & 0xFFFFFFFF)
	leafSig, okLeaf := signSingleTree(p, parent, leafQ, cRandMsg)
	clearTreeMat(parent, parentOwned)
	if !okLeaf {
		subtleext.ClearBytes(out)
		return nil, pqc.ErrInvalidKey
	}
	out = append(out, leafSig...)
	return out, nil
}

func deriveSubtreeRand(p Parameters, out, seed []byte, loc subtreeLoc) {
	m := p.m
	if m <= 0 || len(seed) < m || len(out) < m {
		return
	}
	xof := keccak.NewSHAKE256()
	xof.Write([]byte("gosuda.pqc.hss.subrand.v1"))
	var lv [4]byte
	var idx [8]byte
	binary.BigEndian.PutUint32(lv[:], uint32(loc.level&0xFF))
	binary.BigEndian.PutUint64(idx[:], loc.treeIdx)
	xof.Write(lv[:])
	xof.Write(idx[:])
	xof.Write(seed[:m])
	xof.Read(out[:m])
	xof.Zeroize()
}

func parseHSSVerifyHeader(dims lmsParamDims, pkRaw, sig []byte) (curPK []byte, singleSig int, ok bool) {
	_, singlePK, sSig, fullSig, okSizes := lmsSizesCore(dims)
	if !okSizes || len(sig) != fullSig || len(pkRaw) != 4+singlePK || len(pkRaw) < 4 {
		return nil, 0, false
	}
	nspk, okN := lmsReadU32BECore(sig, 0)
	if !okN || int(nspk) != int(dims.levels)-1 {
		return nil, 0, false
	}
	return pkRaw[4:], sSig, true
}

func hssLevelSlices(dims lmsParamDims, sig []byte, lv int) (lvSig, nextPK []byte, pkHi int, ok bool) {
	sigLo, sigHi, pkLo, pkHi, okLv := lmsHSSLevelBoundsCore(dims, lv)
	if !okLv {
		return nil, nil, 0, false
	}
	lvSig, okSig := sliceRange(sig, sigLo, sigHi)
	nextPK, okPK := sliceRange(sig, pkLo, pkHi)
	if !okSig || !okPK {
		return nil, nil, 0, false
	}
	return lvSig, nextPK, pkHi, true
}

func verifyHSSChain(p Parameters, pkRaw, msg, sig []byte) error {
	dims := p.dims()
	curPK, singleSig, ok := parseHSSVerifyHeader(dims, pkRaw, sig)
	if !ok {
		return pqc.ErrInvalidSignature
	}
	leafOff := 4
	for lv := range p.levels - 1 {
		lvSig, nextPK, pkHi, okLv := hssLevelSlices(dims, sig, lv)
		if !okLv || !verifySingleTree(p, curPK, nextPK, lvSig) {
			return pqc.ErrInvalidSignature
		}
		curPK = nextPK
		leafOff = pkHi
	}
	leafSig, okLeaf := sliceRange(sig, leafOff, len(sig))
	if !okLeaf || len(leafSig) != singleSig || !verifySingleTree(p, curPK, msg, leafSig) {
		return pqc.ErrInvalidSignature
	}
	return nil
}

// Verify checks an RFC 8554 LMS or HSS signature against pk.
func (pk *PublicKey) Verify(msg, sig []byte) error {
	if pk == nil || !pk.ok {
		return pqc.ErrInvalidKey
	}
	p := pk.params
	if len(sig) != p.SignatureSize() {
		return pqc.ErrInvalidSignature
	}
	if p.levels == 1 {
		if !verifySingleTree(p, pk.raw, msg, sig) {
			return pqc.ErrInvalidSignature
		}
		return nil
	}
	return verifyHSSChain(p, pk.raw, msg, sig)
}

// Destroy wipes secret seed material and marks sk unusable.
func (sk *PrivateKey) Destroy() {
	if sk == nil {
		return
	}
	sk.mu.Lock()
	defer sk.mu.Unlock()
	if sk.destroyed {
		return
	}
	subtleext.Clear32(&sk.rootSeed)
	subtleext.ClearBytes(sk.rootI[:])
	subtleext.ClearBytes(sk.leaseID[:])
	subtleext.ClearBytes(sk.rootTree)
	sk.destroyed = true
}
