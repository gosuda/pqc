// Package xmss implements NIST SP 800-208 / RFC 8391 XMSS and XMSS^MT stateful hash-based
// signatures bound strictly to an atomic StateStore and authenticated sealed key blobs.
package xmss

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
	"gosuda.org/pqc/internal/keccak"
	"gosuda.org/pqc/internal/secretmem"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/sign/stateful"
	"gosuda.org/pqc/sign/stateful/internal/statecore"
)

const defaultSignTimeout = 30 * time.Second

// PublicKey is an immutable RFC 8391 / SP 800-208 XMSS/XMSS^MT verification key.
type PublicKey struct {
	params  Parameters
	root    [32]byte
	pubSeed [32]byte
	raw     [68]byte
	ok      bool
}

// NewPublicKey parses a 68-byte RFC 8391 XMSS/XMSS^MT public key (oid || root || SEED).
func NewPublicKey(params Parameters, encoding []byte) (*PublicKey, error) {
	if !params.valid() {
		return nil, pqc.ErrInvalidInput
	}
	if !xmssValidatePKHeaderCore(encoding, params.oid) {
		return nil, pqc.ErrInvalidKey
	}
	pk := &PublicKey{params: params, ok: true}
	copy(pk.raw[:], encoding)
	copy(pk.root[:], encoding[4:36])
	copy(pk.pubSeed[:], encoding[36:68])
	return pk, nil
}

// Parameters returns the parameter set of pk.
func (pk *PublicKey) Parameters() Parameters {
	if pk == nil {
		return Parameters{}
	}
	return pk.params
}

// Bytes returns a fresh copy of the 68-byte public key.
func (pk *PublicKey) Bytes() []byte {
	if pk == nil || !pk.ok {
		return nil
	}
	out := make([]byte, 68)
	copy(out, pk.raw[:])
	return out
}

// Equal reports whether pk and x represent the same public key.
func (pk *PublicKey) Equal(x crypto.PublicKey) bool {
	other, ok := x.(*PublicKey)
	if !ok || pk == nil || other == nil || !pk.ok || !other.ok || pk.params.paramID() != other.params.paramID() {
		return false
	}
	return subtle.ConstantTimeCompare(pk.raw[:], other.raw[:]) == 1
}

// PrivateKey is an atomic-StateStore-bound XMSS/XMSS^MT signer implementing crypto.Signer.
type PrivateKey struct {
	mu sync.Mutex
	// +checklocks:mu
	destroyed bool
	params    Parameters
	keyID     [32]byte // zeroize:public
	// +checklocks:mu
	createdPID int64
	// +checklocks:mu
	store stateful.StateStore
	// +checklocks:mu
	leaseID [16]byte
	// +checklocks:mu
	skSeed [32]byte
	// +checklocks:mu
	skPRF [32]byte
	// +checklocks:mu
	topTree [][32]byte
	pub     *PublicKey
}

func computeKeyID(p Parameters, pubRaw *[68]byte) [32]byte {
	h := keccak.NewSHA3256()
	h.Write([]byte("gosuda.pqc.xmss.keyid.v1"))
	var pid [4]byte
	binary.BigEndian.PutUint32(pid[:], p.paramID())
	h.Write(pid[:])
	h.Write(pubRaw[:])
	var out [32]byte
	h.Read(out[:])
	h.Zeroize()
	return out
}

// GenerateKey generates a new XMSS/XMSS^MT keypair, initializes store, and returns (sealedBlob, *PrivateKey, error).
func GenerateKey(ctx context.Context, params Parameters, store stateful.StateStore, wrapKey []byte) ([]byte, *PrivateKey, error) {
	if !params.valid() || store == nil || len(wrapKey) != stateful.WrapKeySize {
		return nil, nil, pqc.ErrInvalidInput
	}
	var skSeed, skPRF, pubSeed [32]byte
	_, _ = rand.Read(skSeed[:])
	_, _ = rand.Read(skPRF[:])
	_, _ = rand.Read(pubSeed[:])
	defer subtleext.Clear32(&skSeed)
	defer subtleext.Clear32(&skPRF)

	kctx := xmssCtx{p: params, skSeed: &skSeed, pubSeed: &pubSeed}
	var topTree [][32]byte
	secretmem.Do(func() {
		topTree = kctx.buildSubtree(uint32((params.layers-1)&0xFF), 0)
	})
	tree := topTree
	if len(tree) < 2 {
		return nil, nil, pqc.ErrInvalidInput
	}
	pub := &PublicKey{params: params, root: tree[1], pubSeed: pubSeed, ok: true}
	binary.BigEndian.PutUint32(pub.raw[0:4], params.oid)
	copy(pub.raw[4:36], pub.root[:])
	copy(pub.raw[36:68], pub.pubSeed[:])

	keyID := computeKeyID(params, &pub.raw)
	if err := store.Init(ctx, keyID, 0, params.MaxSignatures()); err != nil {
		subtleext.Clear32Slice(topTree)
		return nil, nil, err
	}
	leaseID, _, err := store.AcquireLease(ctx, keyID, time.Hour)
	if err != nil {
		subtleext.Clear32Slice(topTree)
		return nil, nil, err
	}

	var plain [96]byte
	copy(plain[0:32], skSeed[:])
	copy(plain[32:64], skPRF[:])
	copy(plain[64:96], pubSeed[:])
	defer subtleext.ClearBytes(plain[:])

	hdr := statecore.BlobHeader{SchemeID: statecore.SchemeXMSS, ParamID: params.paramID(), KeyID: keyID}
	var blob []byte
	var sealErr error
	secretmem.Do(func() {
		blob, sealErr = statecore.SealKeyBlob(wrapKey, hdr, plain[:])
	})
	if sealErr != nil {
		subtleext.Clear32Slice(topTree)
		return nil, nil, sealErr
	}
	sk := &PrivateKey{
		params: params, keyID: keyID, createdPID: int64(os.Getpid()),
		store: store, leaseID: leaseID, skSeed: skSeed, skPRF: skPRF, topTree: topTree, pub: pub,
	}
	return blob, sk, nil
}

// OpenPrivateKey decrypts sealedBlob, requires keyID to already exist in store, and acquires a fencing lease.
func OpenPrivateKey(ctx context.Context, sealedBlob []byte, store stateful.StateStore, wrapKey []byte) (*PrivateKey, error) {
	if store == nil {
		return nil, pqc.ErrInvalidInput
	}
	var paramID uint32
	var keyID [32]byte
	var plain []byte
	var err error
	secretmem.Do(func() {
		paramID, keyID, plain, err = statecore.OpenKeyBlob(sealedBlob, wrapKey, statecore.SchemeXMSS)
	})
	if err != nil {
		return nil, err
	}
	defer subtleext.ClearBytes(plain)
	plainBytes := plain

	params, ok := lookupParamsByID(paramID)
	if !ok || len(plainBytes) != 96 {
		return nil, pqc.ErrInvalidKey
	}
	if _, _, err := store.Current(ctx, keyID); err != nil {
		return nil, err
	}
	leaseID, _, err := store.AcquireLease(ctx, keyID, time.Hour)
	if err != nil {
		return nil, err
	}
	var skSeed, skPRF, pubSeed [32]byte
	defer subtleext.Clear32(&skSeed)
	defer subtleext.Clear32(&skPRF)
	copy(skSeed[:], plainBytes[0:32])
	copy(skPRF[:], plainBytes[32:64])
	copy(pubSeed[:], plainBytes[64:96])

	kctx := xmssCtx{p: params, skSeed: &skSeed, pubSeed: &pubSeed}
	var topTree [][32]byte
	secretmem.Do(func() {
		topTree = kctx.buildSubtree(uint32((params.layers-1)&0xFF), 0)
	})
	tree := topTree
	if len(tree) < 2 {
		return nil, pqc.ErrInvalidKey
	}
	pub := &PublicKey{params: params, root: tree[1], pubSeed: pubSeed, ok: true}
	binary.BigEndian.PutUint32(pub.raw[0:4], params.oid)
	copy(pub.raw[4:36], pub.root[:])
	copy(pub.raw[36:68], pub.pubSeed[:])

	return &PrivateKey{
		params: params, keyID: keyID, createdPID: int64(os.Getpid()),
		store: store, leaseID: leaseID, skSeed: skSeed, skPRF: skPRF, topTree: topTree, pub: pub,
	}, nil
}

// Parameters returns the parameter set of sk.
func (sk *PrivateKey) Parameters() Parameters {
	if sk == nil {
		return Parameters{}
	}
	return sk.params
}

// KeyID returns the 32-byte key identifier binding sk to its StateStore record.
func (sk *PrivateKey) KeyID() [32]byte {
	if sk == nil {
		return [32]byte{}
	}
	return sk.keyID
}

// PublicKey returns the immutable verification key corresponding to sk.
func (sk *PrivateKey) PublicKey() *PublicKey {
	if sk == nil {
		return nil
	}
	return sk.pub
}

// Public implements crypto.Signer.
func (sk *PrivateKey) Public() crypto.PublicKey {
	if sk == nil || sk.pub == nil {
		return nil
	}
	return sk.pub
}

// Remaining returns the number of remaining unreserved OTS signatures in store.
func (sk *PrivateKey) Remaining(ctx context.Context) (uint64, error) {
	if sk == nil {
		return 0, pqc.ErrInvalidKey
	}
	sk.mu.Lock()
	destroyed := sk.destroyed
	store := sk.store
	keyID := sk.keyID
	sk.mu.Unlock()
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
	if sk == nil {
		return 0, pqc.ErrInvalidKey
	}
	sk.mu.Lock()
	defer sk.mu.Unlock()
	if sk.destroyed {
		return 0, pqc.ErrKeyDestroyed
	}
	if sk.store == nil || sk.pub == nil {
		return 0, pqc.ErrInvalidKey
	}
	if statecore.ForkDetected(sk.createdPID) {
		return 0, stateful.ErrForkDetected
	}
	renewer, ok := sk.store.(stateful.LeaseRenewer)
	if !ok {
		return 0, stateful.ErrLeaseRenewalUnsupported
	}
	return renewer.RenewLease(ctx, sk.keyID, sk.leaseID, ttl)
}

type xmssEqualSnap struct {
	paramID uint32
	keyID   [32]byte
	seed    [32]byte
	prf     [32]byte
	ok      bool
}

func equalXMSSSnaps(a, b *xmssEqualSnap) bool {
	return a.ok && b.ok && a.paramID == b.paramID &&
		subtleext.Equal32(&a.keyID, &b.keyID) == 1 &&
		subtleext.Equal32(&a.seed, &b.seed) == 1 &&
		subtleext.Equal32(&a.prf, &b.prf) == 1
}

func (sk *PrivateKey) isAlive() bool {
	sk.mu.Lock()
	defer sk.mu.Unlock()
	return !sk.destroyed && sk.pub != nil
}

// Equal reports whether x is an *xmss.PrivateKey referencing the same live key material.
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
	eq := equalXMSSSnaps(&a, &b)
	subtleext.Clear32(&a.seed)
	subtleext.Clear32(&b.seed)
	subtleext.Clear32(&a.prf)
	subtleext.Clear32(&b.prf)
	return eq
}

func (sk *PrivateKey) snapshotEqual() xmssEqualSnap {
	sk.mu.Lock()
	defer sk.mu.Unlock()
	if sk.destroyed || sk.pub == nil {
		return xmssEqualSnap{}
	}
	return xmssEqualSnap{
		paramID: sk.params.paramID(),
		keyID:   sk.keyID,
		seed:    sk.skSeed,
		prf:     sk.skPRF,
		ok:      true,
	}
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

// Sign implements crypto.Signer using a bounded default timeout context.
func (sk *PrivateKey) Sign(_ io.Reader, msg []byte, opts crypto.SignerOpts) ([]byte, error) {
	if err := validateSignerOpts(opts); err != nil {
		return nil, err
	}
	ctx, cancel := context.WithTimeout(context.Background(), defaultSignTimeout)
	defer cancel()
	return sk.SignContext(ctx, msg)
}

// SignMessage implements crypto.MessageSigner using a bounded default timeout context.
func (sk *PrivateKey) SignMessage(_ io.Reader, msg []byte, opts crypto.SignerOpts) ([]byte, error) {
	if err := validateSignerOpts(opts); err != nil {
		return nil, err
	}
	ctx, cancel := context.WithTimeout(context.Background(), defaultSignTimeout)
	defer cancel()
	return sk.SignContext(ctx, msg)
}

// SignContext verifies zero-value & fork PID safety, reserves 1 OTS leaf index atomically, and signs msg.
func (sk *PrivateKey) SignContext(ctx context.Context, msg []byte) ([]byte, error) {
	if sk == nil {
		return nil, pqc.ErrInvalidKey
	}
	sk.mu.Lock()
	defer sk.mu.Unlock()
	if sk.destroyed {
		return nil, pqc.ErrKeyDestroyed
	}
	if sk.store == nil || sk.pub == nil {
		return nil, pqc.ErrInvalidKey
	}
	if statecore.ForkDetected(sk.createdPID) {
		return nil, stateful.ErrForkDetected
	}
	res, err := sk.store.Reserve(ctx, sk.keyID, sk.leaseID, 1)
	if err != nil {
		return nil, err
	}
	if res.Count != 1 || res.Start >= sk.params.MaxSignatures() {
		return nil, pqc.ErrStateExhausted
	}
	skSeed := sk.skSeed
	skPRF := sk.skPRF
	defer subtleext.Clear32(&skSeed)
	defer subtleext.Clear32(&skPRF)
	key := xmssSignKey{
		p:       sk.params,
		skSeed:  &skSeed,
		skPRF:   &skPRF,
		pub:     sk.pub,
		topTree: sk.topTree,
	}

	var sig []byte
	var signErr error
	secretmem.Do(func() {
		sig, signErr = signAtIndex(key, res.Start, msg)
	})
	return sig, signErr
}

type xmssSignKey struct {
	p       Parameters
	skSeed  *[32]byte
	skPRF   *[32]byte
	pub     *PublicKey
	topTree [][32]byte
}

func sliceBytes(s []byte, lo, hi int) ([]byte, bool) {
	if lo < 0 || hi < lo || hi > len(s) {
		return nil, false
	}
	return s[lo:hi], true
}

func layerSlices(sig []byte, dims xmssParamDims, layer int) (otsSig, authPath []byte, ok bool) {
	otsLo, otsHi, authLo, authHi, okLay := xmssLayerSliceBoundsCore(dims, layer)
	otsSig, okOTS := sliceBytes(sig, otsLo, otsHi)
	authPath, okAuth := sliceBytes(sig, authLo, authHi)
	if !okLay || !okOTS || !okAuth {
		return nil, nil, false
	}
	return otsSig, authPath, true
}

func writeAuthNodes(rem []byte, nodes [][32]byte, startNode, treeH int) ([]byte, bool) {
	nodeIdx := startNode
	for range treeH {
		sib, parent, _, ok := xmssAuthSiblingCore(nodeIdx, len(nodes))
		if !ok || sib < 0 || sib >= len(nodes) || len(rem) < 32 {
			return nil, false
		}
		copy(rem[:32], nodes[sib][:])
		rem = rem[32:]
		nodeIdx = parent
	}
	return rem, true
}

func (kctx xmssCtx) signLayer(topTree [][32]byte, curMsg *[32]byte, coord treeCoord, rem []byte) ([]byte, error) {
	p := kctx.p
	leaves, _, okL := xmssSubtreeNodeCountCore(p.treeH)
	if !okL || uint64(coord.leafIdx) >= uint64(leaves) { //nolint:gosec // leaves in [2, xmssMaxLeaves]
		return nil, pqc.ErrInvalidKey
	}
	otsBytes := p.otsLen * 32
	nodes := topTree
	ephemeral := int(coord.layer) != p.layers-1
	if ephemeral {
		nodes = kctx.buildSubtree(coord.layer, coord.tree)
		defer subtleext.Clear32Slice(nodes)
	}
	if otsBytes <= 0 || len(rem) < otsBytes || len(nodes) < 2 {
		return nil, pqc.ErrInvalidKey
	}
	kctx.wotsSign(rem[:otsBytes], curMsg, coord)
	nextRem, okAuth := writeAuthNodes(rem[otsBytes:], nodes, leaves+int(coord.leafIdx), p.treeH)
	if !okAuth {
		return nil, pqc.ErrInvalidKey
	}
	*curMsg = nodes[1]
	return nextRem, nil
}

func signAtIndex(key xmssSignKey, idx uint64, msg []byte) ([]byte, error) {
	p := key.p
	sigSize := p.SignatureSize()
	if sigSize <= 0 || key.pub == nil {
		return nil, pqc.ErrInvalidKey
	}
	var idx32, r, digest [32]byte
	defer subtleext.Clear32(&r)
	binary.BigEndian.PutUint64(idx32[24:32], idx)
	kctx := xmssCtx{p: p, skSeed: key.skSeed, pubSeed: &key.pub.pubSeed}
	kctx.prf(&r, key.skPRF, &idx32)
	hashMsgIn(p, &digest, msgHashReq{r: &r, root: &key.pub.root, idx: idx, msg: msg})

	sig := make([]byte, sigSize)
	nextOff, okPrefix := xmssEncodeIdxPrefixCore(sig, p.idxBytes, idx, &r)
	rem, okRem := sliceBytes(sig, nextOff, len(sig))
	if !okPrefix || !okRem {
		subtleext.ClearBytes(sig)
		return nil, pqc.ErrInvalidKey
	}
	curMsg := digest
	curTreeIdx := idx

	for layer := range p.layers {
		curLeafIdx, nextTreeIdx, okStep := xmssStepTreeCoordCore(curTreeIdx, p.treeH)
		if !okStep {
			subtleext.ClearBytes(sig)
			return nil, pqc.ErrInvalidKey
		}
		curTreeIdx = nextTreeIdx
		coord := treeCoord{layer: uint32(layer & 0xFF), tree: curTreeIdx, leafIdx: curLeafIdx}
		var err error
		rem, err = kctx.signLayer(key.topTree, &curMsg, coord, rem)
		if err != nil {
			subtleext.ClearBytes(sig)
			return nil, err
		}
	}
	if len(rem) != 0 {
		subtleext.ClearBytes(sig)
		return nil, pqc.ErrInvalidKey
	}
	return sig, nil
}

// Verify verifies an RFC 8391 / SP 800-208 XMSS or XMSS^MT signature against pk.
func Verify(pk *PublicKey, msg, sig []byte) error {
	if pk == nil || !pk.ok {
		return pqc.ErrInvalidKey
	}
	p := pk.params
	dims := p.dims()
	var r [32]byte
	idx, _, ok := xmssDecodeSigPrefixCore(sig, dims, p.MaxSignatures(), &r)
	if !ok {
		return pqc.ErrInvalidSignature
	}
	var cur [32]byte
	hashMsgIn(p, &cur, msgHashReq{r: &r, root: &pk.root, idx: idx, msg: msg})

	vctx := xmssCtx{p: p, pubSeed: &pk.pubSeed}
	curTreeIdx := idx
	for layer := range p.layers {
		otsSig, authPath, okLay := layerSlices(sig, dims, layer)
		curLeafIdx, nextTreeIdx, okStep := xmssStepTreeCoordCore(curTreeIdx, p.treeH)
		if !okLay || !okStep {
			return pqc.ErrInvalidSignature
		}
		curTreeIdx = nextTreeIdx
		loc := treeCoord{layer: uint32(layer & 0xFF), tree: curTreeIdx, leafIdx: curLeafIdx}
		var leaf, root [32]byte
		vctx.wotsPKFromSig(&leaf, otsSig, &cur, loc)
		vctx.computeRootFromAuth(&root, &leaf, authPath, loc)
		cur = root
	}
	if subtle.ConstantTimeCompare(cur[:], pk.root[:]) != 1 {
		return pqc.ErrInvalidSignature
	}
	return nil
}

// Destroy wipes secret key material and marks sk unusable.
func (sk *PrivateKey) Destroy() {
	if sk == nil {
		return
	}
	sk.mu.Lock()
	defer sk.mu.Unlock()
	if sk.destroyed {
		return
	}
	subtleext.Clear32(&sk.skSeed)
	subtleext.Clear32(&sk.skPRF)
	subtleext.ClearBytes(sk.leaseID[:])
	subtleext.Clear32Slice(sk.topTree)
	sk.destroyed = true
}
