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
	"gosuda.org/pqc/conservative/internal/keccak"
	"gosuda.org/pqc/conservative/internal/secretmem"
	"gosuda.org/pqc/conservative/internal/subtleext"
	"gosuda.org/pqc/conservative/sign/stateful"
	"gosuda.org/pqc/conservative/sign/stateful/internal/statecore"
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
	if len(encoding) != 68 {
		return nil, pqc.ErrInvalidKey
	}
	if binary.BigEndian.Uint32(encoding[0:4]) != params.oid {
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
	topTree := kctx.buildSubtree(uint32((params.layers-1)&0xFF), 0)
	if len(topTree) < 2 {
		return nil, nil, pqc.ErrInvalidInput
	}
	pub := &PublicKey{params: params, root: topTree[1], pubSeed: pubSeed, ok: true}
	binary.BigEndian.PutUint32(pub.raw[0:4], params.oid)
	copy(pub.raw[4:36], pub.root[:])
	copy(pub.raw[36:68], pub.pubSeed[:])

	keyID := computeKeyID(params, &pub.raw)
	if err := store.Init(ctx, keyID, 0, params.MaxSignatures()); err != nil {
		return nil, nil, err
	}
	leaseID, _, err := store.AcquireLease(ctx, keyID, time.Hour)
	if err != nil {
		return nil, nil, err
	}

	var plain [96]byte
	copy(plain[0:32], skSeed[:])
	copy(plain[32:64], skPRF[:])
	copy(plain[64:96], pubSeed[:])
	defer subtleext.ClearBytes(plain[:])

	hdr := statecore.BlobHeader{SchemeID: statecore.SchemeXMSS, ParamID: params.paramID(), KeyID: keyID}
	blob, err := statecore.SealKeyBlob(wrapKey, hdr, plain[:])
	if err != nil {
		return nil, nil, err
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
	paramID, keyID, plain, err := statecore.OpenKeyBlob(sealedBlob, wrapKey, statecore.SchemeXMSS)
	if err != nil {
		return nil, err
	}
	defer subtleext.ClearBytes(plain)

	params, ok := lookupParamsByID(paramID)
	if !ok || len(plain) != 96 {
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
	copy(skSeed[:], plain[0:32])
	copy(skPRF[:], plain[32:64])
	copy(pubSeed[:], plain[64:96])

	kctx := xmssCtx{p: params, skSeed: &skSeed, pubSeed: &pubSeed}
	topTree := kctx.buildSubtree(uint32((params.layers-1)&0xFF), 0)
	if len(topTree) < 2 {
		return nil, pqc.ErrInvalidKey
	}
	pub := &PublicKey{params: params, root: topTree[1], pubSeed: pubSeed, ok: true}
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
		if o != nil && (o.Hash != 0 || o.Context != "") {
			return pqc.ErrInvalidInput
		}
		return nil
	case crypto.Hash:
		if o != 0 {
			return pqc.ErrInvalidInput
		}
		return nil
	default:
		return pqc.ErrInvalidInput
	}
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
	secretmem.Do(func() {
		sig = signAtIndex(key, res.Start, msg)
	})
	return sig, nil
}

type xmssSignKey struct {
	p       Parameters
	skSeed  *[32]byte
	skPRF   *[32]byte
	pub     *PublicKey
	topTree [][32]byte
}

func writeAuthNodes(rem []byte, nodes [][32]byte, startNode, treeH int) []byte {
	nodeIdx := startNode
	for range treeH {
		sib := nodeIdx ^ 1
		if len(rem) < 32 || sib < 0 || sib >= len(nodes) {
			break
		}
		copy(rem[:32], nodes[sib][:])
		rem = rem[32:]
		nodeIdx >>= 1
	}
	return rem
}

func (kctx xmssCtx) signLayer(topTree [][32]byte, curMsg *[32]byte, coord treeCoord, rem []byte) ([]byte, bool) {
	p := kctx.p
	otsBytes := p.otsLen * 32
	leaves := 1 << uint8(p.treeH&31)
	nodes := topTree
	ephemeral := int(coord.layer) != p.layers-1
	if ephemeral {
		nodes = kctx.buildSubtree(coord.layer, coord.tree)
		defer subtleext.Clear32Slice(nodes)
	}
	if otsBytes <= 0 || len(rem) < otsBytes || len(nodes) < 2 {
		return rem, false
	}
	kctx.wotsSign(rem[:otsBytes], curMsg, coord)
	nextRem := writeAuthNodes(rem[otsBytes:], nodes, leaves+int(coord.leafIdx), p.treeH)
	*curMsg = nodes[1]
	return nextRem, true
}

func signAtIndex(key xmssSignKey, idx uint64, msg []byte) []byte {
	p := key.p
	var idx32, r, digest [32]byte
	binary.BigEndian.PutUint64(idx32[24:32], idx)
	kctx := xmssCtx{p: p, skSeed: key.skSeed, pubSeed: &key.pub.pubSeed}
	kctx.prf(&r, key.skPRF, &idx32)
	hashMsgIn(p, &digest, msgHashReq{r: &r, root: &key.pub.root, idx: idx, msg: msg})

	sig := make([]byte, p.SignatureSize())
	rem := writeSigPrefix(sig, p.idxBytes, idx, &r)
	curMsg := digest
	treeMask := (uint64(1) << uint8(p.treeH&31)) - 1
	curTreeIdx := idx >> uint8(p.treeH&31)
	curLeafIdx := uint32((idx & treeMask) & 0xFFFFFFFF)

	for layer := range p.layers {
		coord := treeCoord{layer: uint32(layer & 0xFF), tree: curTreeIdx, leafIdx: curLeafIdx}
		var ok bool
		rem, ok = kctx.signLayer(key.topTree, &curMsg, coord, rem)
		if !ok {
			break
		}
		curLeafIdx = uint32((curTreeIdx & treeMask) & 0xFFFFFFFF)
		curTreeIdx >>= uint8(p.treeH & 31)
	}
	subtleext.Clear32(&r)
	return sig
}

func takeBytes(s []byte, n int) (head, tail []byte, ok bool) {
	if n < 0 || len(s) < n {
		return nil, nil, false
	}
	return s[:n], s[n:], true
}

func writeSigPrefix(sig []byte, idxB int, idx uint64, r *[32]byte) []byte {
	if idxB <= 0 || idxB > 8 {
		return nil
	}
	idxPart, rem, ok := takeBytes(sig, idxB)
	if !ok {
		return nil
	}
	rPart, rest, ok := takeBytes(rem, 32)
	if !ok {
		return nil
	}
	for b := range idxPart {
		shift := uint8(((idxB - 1 - b) * 8) & 63)
		idxPart[b] = byte((idx >> shift) & 0xFF)
	}
	copy(rPart, r[:])
	return rest
}

func parseVerifyPrefix(p Parameters, sig []byte) (idx uint64, r [32]byte, rem []byte, ok bool) {
	idxB := p.idxBytes
	if len(sig) != p.SignatureSize() || idxB <= 0 || idxB > 8 {
		return 0, r, nil, false
	}
	idxPart, tail, ok := takeBytes(sig, idxB)
	if !ok {
		return 0, r, nil, false
	}
	rPart, rest, ok := takeBytes(tail, 32)
	if !ok {
		return 0, r, nil, false
	}
	for _, bv := range idxPart {
		idx = (idx << 8) | uint64(bv)
	}
	if idx >= p.MaxSignatures() {
		return 0, r, nil, false
	}
	copy(r[:], rPart)
	return idx, r, rest, true
}

func takeLayerSig(rem []byte, otsBytes, authBytes int) (otsSig, authPath, nextRem []byte, ok bool) {
	if otsBytes <= 0 || authBytes <= 0 {
		return nil, nil, nil, false
	}
	var ok1, ok2 bool
	otsSig, rem, ok1 = takeBytes(rem, otsBytes)
	authPath, nextRem, ok2 = takeBytes(rem, authBytes)
	return otsSig, authPath, nextRem, ok1 && ok2
}

// Verify verifies an RFC 8391 / SP 800-208 XMSS or XMSS^MT signature against pk.
func Verify(pk *PublicKey, msg, sig []byte) error {
	if pk == nil || !pk.ok {
		return pqc.ErrInvalidKey
	}
	p := pk.params
	idx, r, rem, ok := parseVerifyPrefix(p, sig)
	if !ok {
		return pqc.ErrInvalidSignature
	}
	var cur [32]byte
	hashMsgIn(p, &cur, msgHashReq{r: &r, root: &pk.root, idx: idx, msg: msg})

	vctx := xmssCtx{p: p, pubSeed: &pk.pubSeed}
	treeMask := (uint64(1) << uint8(p.treeH&31)) - 1
	curTreeIdx := idx >> uint8(p.treeH&31)
	curLeafIdx := uint32((idx & treeMask) & 0xFFFFFFFF)
	otsBytes, authBytes := p.otsLen*32, p.treeH*32
	for layer := range p.layers {
		var otsSig, authPath []byte
		otsSig, authPath, rem, ok = takeLayerSig(rem, otsBytes, authBytes)
		if !ok {
			return pqc.ErrInvalidSignature
		}
		loc := treeCoord{layer: uint32(layer & 0xFF), tree: curTreeIdx, leafIdx: curLeafIdx}
		var leaf, root [32]byte
		vctx.wotsPKFromSig(&leaf, otsSig, &cur, loc)
		vctx.computeRootFromAuth(&root, &leaf, authPath, loc)
		cur = root
		curLeafIdx = uint32((curTreeIdx & treeMask) & 0xFFFFFFFF)
		curTreeIdx >>= uint8(p.treeH & 31)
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
