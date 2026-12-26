package mceliece

import (
	"crypto"
	"crypto/rand"
	"crypto/subtle"
	"encoding/binary"
	"sync"

	"gosuda.org/pqc"
	"gosuda.org/pqc/conservative/internal/keccak"
	"gosuda.org/pqc/conservative/internal/secretmem"
	"gosuda.org/pqc/conservative/internal/slicealias"
	"gosuda.org/pqc/conservative/internal/subtleext"
)

// PublicKey is an immutable Classic McEliece encapsulation key backed by a pointer-free
// (noscan) byte slice implementing crypto.Encapsulator.
type PublicKey struct {
	params Parameters
	raw    []byte // pointer-free noscan buffer of length params.pkBytes
	ok     bool
}

// NewPublicKey parses and validates a Classic McEliece public key.
func NewPublicKey(params Parameters, encoding []byte) (*PublicKey, error) {
	if !params.valid() {
		return nil, pqc.ErrInvalidInput
	}
	if len(encoding) != params.pkBytes {
		return nil, pqc.ErrInvalidKey
	}
	if rem := params.k & 7; rem != 0 && params.pkRowBytes > 0 {
		padMask := byte(0xFF) << uint8(rem)
		cur := encoding
		for range params.mt {
			if len(cur) < params.pkRowBytes {
				return nil, pqc.ErrInvalidKey
			}
			if cur[params.pkRowBytes-1]&padMask != 0 {
				return nil, pqc.ErrInvalidKey
			}
			cur = cur[params.pkRowBytes:]
		}
	}
	buf := make([]byte, params.pkBytes)
	copy(buf, encoding)
	return &PublicKey{params: params, raw: buf, ok: true}, nil
}

// Parameters returns the parameter set of pk.
func (pk *PublicKey) Parameters() Parameters {
	if pk == nil {
		return Parameters{}
	}
	return pk.params
}

// Bytes returns a fresh copy of the public key encoding.
func (pk *PublicKey) Bytes() []byte {
	if pk == nil || !pk.ok {
		return nil
	}
	out := make([]byte, len(pk.raw))
	copy(out, pk.raw)
	return out
}

// Equal reports whether pk and x represent the same public key.
func (pk *PublicKey) Equal(x crypto.PublicKey) bool {
	other, ok := x.(*PublicKey)
	if !ok || pk == nil || other == nil || !pk.ok || !other.ok || pk.params.id != other.params.id {
		return false
	}
	return subtle.ConstantTimeCompare(pk.raw, other.raw) == 1
}

// Encapsulate implements crypto.Encapsulator, returning (sharedKey, ciphertext).
//
// nopanic:allow-stdlib-encapsulator
func (pk *PublicKey) Encapsulate() (sharedKey, ciphertext []byte) {
	if pk == nil || !pk.ok {
		panic("pqc: uninitialized public key")
	}
	ss := make([]byte, SharedKeySize)
	ct := make([]byte, pk.params.ctBytes)
	if err := pk.EncapsulateTo(ss, ct); err != nil {
		panic(err)
	}
	return ss, ct
}

// EncapsulateTo writes the shared secret and ciphertext into exact-length buffers.
func (pk *PublicKey) EncapsulateTo(sharedKey, ciphertext []byte) error {
	if pk == nil || !pk.ok {
		return pqc.ErrInvalidKey
	}
	if len(sharedKey) != SharedKeySize || len(ciphertext) != pk.params.ctBytes {
		return pqc.ErrShortBuffer
	}
	if slicealias.AnyOverlap(sharedKey, ciphertext) {
		return pqc.ErrInvalidInput
	}
	var seed [EncapsSeedSize]byte
	_, _ = rand.Read(seed[:])
	pk.encapsFromSeed(sharedKey, ciphertext, &seed)
	subtleext.Clear32(&seed)
	return nil
}

func (pk *PublicKey) encapsFromSeed(sharedKey, ciphertext []byte, seed *[EncapsSeedSize]byte) {
	p := pk.params
	nBytes, ctB := p.n>>3, p.ctBytes
	if nBytes <= 0 || nBytes > maxNBytes || ctB <= 0 || ctB > maxCTBytes {
		return
	}
	var eBytes [maxNBytes]byte
	var ctBuf [maxCTBytes]byte
	var ssBuf [SharedKeySize]byte
	eSlice := eBytes[:nBytes]
	ctSlice := ctBuf[:ctB]
	secretmem.Do(func() {
		sampleFixedWeightE(p, eSlice, seed)
		computeSyndrome(p, ctSlice, pk.raw, eSlice)
		hashSession(&ssBuf, 1, eSlice, ctSlice)
	})
	copy(ciphertext, ctSlice)
	copy(sharedKey, ssBuf[:])
	subtleext.ClearBytes(eSlice)
	subtleext.Clear32(&ssBuf)
}

// PrivateKey is a Classic McEliece decapsulation key implementing crypto.Decapsulator.
type PrivateKey struct {
	mu sync.RWMutex
	// +checklocks:mu
	destroyed bool
	params    Parameters
	// +checklocks:mu
	hasSeed bool
	// +checklocks:mu
	seed [SeedSize]byte
	// +checklocks:mu
	g [maxT + 1]uint16
	// +checklocks:mu
	cbits []byte
	// +checklocks:mu
	s [maxNBytes]byte
	// +checklocks:mu
	raw []byte
	pub *PublicKey
}

// GenerateKey generates a fresh Classic McEliece keypair using a temporary workspace.
func GenerateKey(params Parameters) (*PrivateKey, error) {
	ws, err := NewWorkspace(params)
	if err != nil {
		return nil, err
	}
	defer ws.Destroy()
	return GenerateKeyWithWorkspace(ws)
}

// GenerateKeyWithWorkspace generates a fresh Classic McEliece keypair reusing caller-owned ws.
func GenerateKeyWithWorkspace(ws *Workspace) (*PrivateKey, error) {
	if ws == nil || !ws.params.valid() {
		return nil, pqc.ErrInvalidInput
	}
	var seed [SeedSize]byte
	_, _ = rand.Read(seed[:])
	defer subtleext.Clear32(&seed)
	return NewPrivateKeyWithWorkspace(ws, seed[:])
}

// NewPrivateKey derives a Classic McEliece keypair from a 32-byte seed using a temporary workspace.
func NewPrivateKey(params Parameters, seed []byte) (*PrivateKey, error) {
	if !params.valid() {
		return nil, pqc.ErrInvalidInput
	}
	if len(seed) != SeedSize {
		return nil, pqc.ErrInvalidKey
	}
	ws, err := NewWorkspace(params)
	if err != nil {
		return nil, err
	}
	defer ws.Destroy()
	return NewPrivateKeyWithWorkspace(ws, seed)
}

// GenerateKeyBytesWithWorkspace derives raw (pk, sk) bytes from seed directly into caller buffers
// reusing ws with 0 heap allocations per call.
func GenerateKeyBytesWithWorkspace(ws *Workspace, seed, pkDst, skDst []byte) error {
	if ws == nil || !ws.params.valid() {
		return pqc.ErrInvalidInput
	}
	p := ws.params
	if len(seed) != SeedSize {
		return pqc.ErrInvalidKey
	}
	if len(pkDst) != p.pkBytes || len(skDst) != p.skBytes {
		return pqc.ErrShortBuffer
	}
	ws.mu.Lock()
	defer ws.mu.Unlock()
	if ws.closed {
		return pqc.ErrKeyDestroyed
	}
	defer ws.clearScratchLocked()
	return ws.generateSeededLocked(seed, pkDst, skDst)
}

// NewPrivateKeyWithWorkspace derives a Classic McEliece keypair from a 32-byte delta seed reusing ws.
func NewPrivateKeyWithWorkspace(ws *Workspace, seed []byte) (*PrivateKey, error) {
	if ws == nil || !ws.params.valid() {
		return nil, pqc.ErrInvalidInput
	}
	p := ws.params
	skB := p.skBytes
	if p.pkBytes <= 0 || skB <= 0 || skB > 14120 {
		return nil, pqc.ErrInvalidInput
	}
	pkRaw := make([]byte, p.pkBytes)
	var skBuf [14120]byte
	skRaw := skBuf[:skB]
	defer subtleext.ClearBytes(skRaw)
	if err := GenerateKeyBytesWithWorkspace(ws, seed, pkRaw, skRaw); err != nil {
		return nil, err
	}
	pub := &PublicKey{params: p, raw: pkRaw, ok: true}
	sk, err := newPrivateKeyFromParts(p, skRaw, pub)
	if err != nil {
		return nil, err
	}
	copy(sk.seed[:], seed)
	sk.hasSeed = true
	return sk, nil
}

func readSortedPerm(sortBuf []uint64, remPRG []byte) ([]byte, bool, bool) {
	for i := range sortBuf {
		if len(remPRG) < 4 {
			return nil, false, true
		}
		v := binary.LittleEndian.Uint32(remPRG[:4])
		remPRG = remPRG[4:]
		sortBuf[i] = (uint64(v) << 16) | uint64(i&0xFFFF)
	}
	uint64Sort(sortBuf)
	for i := 1; i < len(sortBuf); i++ {
		if (sortBuf[i] >> 16) == (sortBuf[i-1] >> 16) {
			return remPRG, false, false
		}
	}
	return remPRG, true, false
}

func readBetaElements(beta []uint16, remPRG []byte, gfMask uint16) bool {
	for i := range beta {
		if len(remPRG) < 2 {
			return false
		}
		beta[i] = binary.LittleEndian.Uint16(remPRG[:2]) & gfMask
		remPRG = remPRG[2:]
	}
	return true
}

type fieldSampleSlices struct {
	sortBuf []uint64
	perm    []uint16
	support []uint16
	beta    []uint16
	gPoly   []uint16
}

func takeBytes(s []byte, n int) (head, tail []byte, ok bool) {
	if n < 0 || len(s) < n {
		return nil, nil, false
	}
	return s[:n], s[n:], true
}

func takeU64(s []uint64, n int) ([]uint64, bool) {
	if n < 0 || len(s) < n {
		return nil, false
	}
	return s[:n], true
}

// +checklocks:ws.mu
func (ws *Workspace) getFieldSampleSlices() (fieldSampleSlices, bool) {
	q, t := ws.params.q, ws.params.t
	if q <= 0 || t <= 0 {
		return fieldSampleSlices{}, false
	}
	sb, ok1 := takeU64(ws.sortBuf, q)
	pm, _, ok2 := takeU16(ws.perm, q)
	sp, _, ok3 := takeU16(ws.support, q)
	bt, _, ok4 := takeU16(ws.beta, t)
	gp, _, ok5 := takeU16(ws.gPoly, t+1)
	if !ok1 || !ok2 || !ok3 || !ok4 || !ok5 {
		return fieldSampleSlices{}, false
	}
	return fieldSampleSlices{sortBuf: sb, perm: pm, support: sp, beta: bt, gPoly: gp}, true
}

// +checklocks:ws.mu
func (ws *Workspace) sampleFieldOrderAndPoly(remPRG []byte) (ok, fatal bool) {
	b, valid := ws.getFieldSampleSlices()
	if !valid {
		return false, true
	}
	remPRG, unique, fatal := readSortedPerm(b.sortBuf, remPRG)
	if fatal || !unique {
		return false, fatal
	}
	p := ws.params
	perm, support := b.perm, b.support
	for i, sv := range b.sortBuf {
		if i >= len(perm) || i >= len(support) {
			break
		}
		idx := uint16(sv & 0xFFFF)
		perm[i] = idx
		support[i] = bitReverseM(idx, p.m)
	}
	if !readBetaElements(b.beta, remPRG, uint16((p.q-1)&0xFFFF)) {
		return false, true
	}
	return genPolyFromSeed(p, b.gPoly, b.beta, ws.polyMat), false
}

type keygenFinalIn struct {
	delta *[SeedSize]byte
	cMask uint64
	sPart []byte
	pkDst []byte
	skDst []byte
}

// invertPermCT computes perm = perm^-1 in constant time via sorting network (zero secret indexing).
func invertPermCT(perm []uint16, sortA []uint64) {
	n := len(perm)
	if n == 0 || len(sortA) < n {
		return
	}
	sa := sortA[:n]
	for i, pv := range perm {
		sa[i] = (uint64(pv) << 16) | uint64(i&0xFFFF)
	}
	uint64Sort(sa)
	for i, sv := range sa {
		perm[i] = uint16(sv & 0xFFFF)
	}
}

// +checklocks:ws.mu
func (ws *Workspace) finalizeKeygenParts(in keygenFinalIn) error {
	p := ws.params
	q, t, cbB := p.q, p.t, p.cbitsBytes
	perm, _, ok1 := takeU16(ws.perm, q)
	sortA, ok2 := takeU64(ws.benes.sortA, q)
	gPoly, _, ok3 := takeU16(ws.gPoly, t)
	if q <= 0 || t <= 0 || !ok1 || !ok2 || !ok3 {
		return pqc.ErrInvalidInput
	}
	invertPermCT(perm, sortA)
	_, cbTail, okOff := takeBytes(in.skDst, 40+2*t)
	cbitsSlice, _, okCB := takeBytes(cbTail, cbB)
	if cbB <= 0 || !okOff || !okCB {
		return pqc.ErrShortBuffer
	}
	computeControlBits(p.m, perm, cbitsSlice, &ws.benes)
	ws.packPublicKey(in.pkDst)
	packSecretKeyBytes(p, in.skDst, secretKeyPackIn{
		delta: in.delta, cMask: in.cMask, g: gPoly, cbits: cbitsSlice, sBytes: in.sPart,
	})
	return nil
}

// +checklocks:ws.mu
func (ws *Workspace) generateSeededLocked(seed, pkDst, skDst []byte) error {
	p := ws.params
	sLen := p.n >> 3
	prg := ws.prgBuf
	if sLen <= 0 || len(prg) < sLen+32 {
		return pqc.ErrInvalidInput
	}
	nextDelta := prg[len(prg)-32:]
	var delta [SeedSize]byte
	copy(delta[:], seed)
	defer subtleext.Clear32(&delta)

	for {
		xof := keccak.NewSHAKE256()
		prefix := [1]byte{64}
		xof.Write(prefix[:])
		xof.Write(delta[:])
		xof.Read(prg)
		xof.Zeroize()

		ok, fatal := ws.sampleFieldOrderAndPoly(prg[sLen:])
		if fatal {
			return pqc.ErrInvalidInput
		}
		if !ok {
			copy(delta[:], nextDelta)
			continue
		}
		cMask, ok := ws.buildAndReduceMatrix()
		if !ok {
			copy(delta[:], nextDelta)
			continue
		}
		return ws.finalizeKeygenParts(keygenFinalIn{
			delta: &delta, cMask: cMask, sPart: prg[:sLen], pkDst: pkDst, skDst: skDst,
		})
	}
}

func unpackGoppaPoly(g *[maxT + 1]uint16, rem []byte, p Parameters) ([]byte, bool) {
	t := p.t
	if t <= 0 || t > maxT {
		return nil, false
	}
	gfMask := uint16((p.q - 1) & 0xFFFF)
	for i := range t {
		if len(rem) < 2 {
			return nil, false
		}
		g[i] = binary.LittleEndian.Uint16(rem[:2]) & gfMask
		rem = rem[2:]
	}
	g[t] = 1
	return rem, true
}

func validSKRawSize(params Parameters, skRaw []byte) bool {
	sLen := params.n >> 3
	return len(skRaw) == params.skBytes && len(skRaw) >= 40 && params.t > 0 && params.t <= maxT && sLen > 0 && sLen <= maxNBytes && params.cbitsBytes > 0
}

func newPrivateKeyFromParts(params Parameters, skRaw []byte, pub *PublicKey) (*PrivateKey, error) {
	if !validSKRawSize(params, skRaw) {
		return nil, pqc.ErrInvalidKey
	}
	sLen, cbB := params.n>>3, params.cbitsBytes
	if sLen <= 0 || sLen > maxNBytes || cbB <= 0 || len(skRaw) < 40 {
		return nil, pqc.ErrInvalidKey
	}
	sk := &PrivateKey{params: params, cbits: make([]byte, cbB), raw: make([]byte, params.skBytes), pub: pub}
	copy(sk.raw, skRaw)
	rem, ok := unpackGoppaPoly(&sk.g, skRaw[40:], params)
	if !ok {
		return nil, pqc.ErrInvalidKey
	}
	cbPart, rem2, ok := takeBytes(rem, cbB)
	if !ok {
		return nil, pqc.ErrInvalidKey
	}
	sPart, _, ok := takeBytes(rem2, sLen)
	if !ok {
		return nil, pqc.ErrInvalidKey
	}
	copy(sk.cbits, cbPart)
	copy(sk.s[:], sPart)
	return sk, nil
}

// NewPrivateKeyFromExpanded parses an expanded Classic McEliece private key paired with its public key,
// verifying PK/SK algebraic consistency via a 128-bit Freivalds check over GF(2) (<= 2^-128 false accept).
func NewPrivateKeyFromExpanded(params Parameters, skEncoding, pkEncoding []byte) (*PrivateKey, error) {
	if !params.valid() {
		return nil, pqc.ErrInvalidInput
	}
	pub, err := NewPublicKey(params, pkEncoding)
	if err != nil {
		return nil, err
	}
	sk, err := newPrivateKeyFromParts(params, skEncoding, pub)
	if err != nil {
		return nil, err
	}
	if !verifyPKSKFreivalds(params, sk, pub) {
		sk.Destroy()
		return nil, pqc.ErrInvalidKey
	}
	return sk, nil
}

// verifyPKSKFreivalds verifies R * H_goppa * [T ; I_k] == 0 over GF(2) for a random 128-row
// binary matrix R using branch-free masked uint64 XORs (zero Gaussian elimination, zero DIV, zero BCE).
func verifyPKSKFreivalds(p Parameters, sk *PrivateKey, pub *PublicKey) bool {
	q, n, mt, k, t, rowB := p.q, p.n, p.mt, p.k, p.t, p.pkRowBytes
	if q <= 0 || q > maxQ || n <= 0 || n > q || mt <= 0 || mt > maxMT || k <= 0 || k > maxQ || mt+k != n || t <= 0 || t > maxT || rowB <= 0 {
		return false
	}
	var support [maxQ]uint16
	recoverSupport(p, &support, sk.cbits)
	defer subtleext.ClearU16(support[:q])

	var invG [maxQ]uint16
	defer subtleext.ClearU16(invG[:n])
	if !computeInvGEvals(p, sk.g[:t+1], support[:n], invG[:n]) {
		return false
	}

	var rSeed [32]byte
	_, _ = rand.Read(rSeed[:])
	xof := keccak.NewSHAKE256()
	xof.Write([]byte("gosuda.pqc.mceliece.freivalds.v1"))
	xof.Write(rSeed[:])
	subtleext.Clear32(&rSeed)

	var rWords [maxMT][2]uint64
	defer clearFreivaldsPairs(rWords[:])
	var raw16 [16]byte
	for r := range mt {
		xof.Read(raw16[:])
		rWords[r][0] = binary.LittleEndian.Uint64(raw16[0:8])
		rWords[r][1] = binary.LittleEndian.Uint64(raw16[8:16])
	}
	xof.Zeroize()
	subtleext.ClearBytes(raw16[:])

	var vL [maxMT][2]uint64
	defer clearFreivaldsPairs(vL[:])
	vR := new([maxQ][2]uint64)
	defer clearFreivaldsPairs(vR[:])

	computeFreivaldsProj(p, &rWords, support[:n], invG[:n], &vL, vR[:k])
	accumulateFreivaldsT(&vL, vR[:k], pub.raw, freivaldsLayout{mt: uint32(mt), k: uint32(k), rowB: uint32(rowB)})

	var diff uint64
	for c := range k {
		diff |= vR[c][0] | vR[c][1]
	}
	return diff == 0
}

func clearFreivaldsPairs(s [][2]uint64) {
	for i := range s {
		s[i][0] = 0
		s[i][1] = 0
	}
}

func computeFreivaldsProj(p Parameters, rWords *[maxMT][2]uint64, support, invG []uint16, vL *[maxMT][2]uint64, vR [][2]uint64) {
	mt, t, m := p.mt, p.t, p.m
	for c, alpha := range support {
		if c >= len(invG) {
			break
		}
		val := invG[c]
		var v0, v1 uint64
		for j := range t {
			for b := range m {
				row := j*m + b
				if row >= 0 && row < maxMT {
					mask := uint64(0) - uint64((val>>uint8(b&15))&1)
					v0 ^= rWords[row][0] & mask
					v1 ^= rWords[row][1] & mask
				}
			}
			val = gfMul(p, val, alpha)
		}
		if c < mt && c < maxMT {
			vL[c][0] = v0
			vL[c][1] = v1
		} else if rc := c - mt; rc >= 0 && rc < len(vR) {
			vR[rc][0] = v0
			vR[rc][1] = v1
		}
	}
}

type freivaldsLayout struct {
	mt   uint32
	k    uint32
	rowB uint32
}

func accumulateFreivaldsT(vL *[maxMT][2]uint64, vR [][2]uint64, pkRaw []byte, lay freivaldsLayout) {
	mt, k, rowB := int(lay.mt), int(lay.k), int(lay.rowB)
	if mt <= 0 || mt > maxMT || k <= 0 || rowB <= 0 {
		return
	}
	remPK := pkRaw
	for r := range mt {
		if len(remPK) < rowB {
			break
		}
		rowBytes := remPK[:rowB]
		remPK = remPK[rowB:]
		vl0, vl1 := vL[r][0], vL[r][1]
		for bi, tb := range rowBytes {
			baseCol := bi << 3
			for bit := range 8 {
				col := baseCol + bit
				if col < 0 || col >= k || col >= len(vR) {
					break
				}
				mask := uint64(0) - uint64((tb>>uint8(bit&7))&1)
				vR[col][0] ^= vl0 & mask
				vR[col][1] ^= vl1 & mask
			}
		}
	}
}

// Parameters returns the parameter set of sk.
func (sk *PrivateKey) Parameters() Parameters {
	if sk == nil {
		return Parameters{}
	}
	return sk.params
}

// PublicKey returns the immutable public key corresponding to sk.
func (sk *PrivateKey) PublicKey() *PublicKey {
	if sk == nil {
		return nil
	}
	return sk.pub
}

// Encapsulator implements crypto.Decapsulator.
func (sk *PrivateKey) Encapsulator() crypto.Encapsulator {
	if sk == nil || sk.pub == nil {
		return nil
	}
	return sk.pub
}

// Seed returns a fresh copy of the 32-byte input seed, or pqc.ErrNoSeed if loaded from expanded bytes.
func (sk *PrivateKey) Seed() ([]byte, error) {
	out := make([]byte, SeedSize)
	if err := sk.SeedTo(out); err != nil {
		return nil, err
	}
	return out, nil
}

// SeedTo writes the 32-byte input seed into dst without allocating.
func (sk *PrivateKey) SeedTo(dst []byte) error {
	if sk == nil {
		return pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed {
		return pqc.ErrKeyDestroyed
	}
	if sk.pub == nil || !sk.params.valid() {
		return pqc.ErrInvalidKey
	}
	if !sk.hasSeed {
		return pqc.ErrNoSeed
	}
	if len(dst) != SeedSize {
		return pqc.ErrShortBuffer
	}
	copy(dst, sk.seed[:])
	return nil
}

// ExpandedBytes returns a fresh copy of the expanded Classic McEliece private key.
func (sk *PrivateKey) ExpandedBytes() ([]byte, error) {
	if sk == nil {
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
	out := make([]byte, len(sk.raw))
	copy(out, sk.raw)
	return out, nil
}

// Decapsulate implements crypto.Decapsulator.
func (sk *PrivateKey) Decapsulate(ciphertext []byte) ([]byte, error) {
	if sk == nil {
		return nil, pqc.ErrInvalidKey
	}
	ss := make([]byte, SharedKeySize)
	if err := sk.DecapsulateTo(ss, ciphertext); err != nil {
		return nil, err
	}
	return ss, nil
}

// DecapsulateTo decapsulates ciphertext in constant time using Goppa Berlekamp-Massey decoding.
func (sk *PrivateKey) DecapsulateTo(sharedKey, ciphertext []byte) error {
	if sk == nil {
		return pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed {
		return pqc.ErrKeyDestroyed
	}
	ctB := sk.params.ctBytes
	if sk.pub == nil || !sk.params.valid() || ctB <= 0 || ctB > maxCTBytes {
		return pqc.ErrInvalidKey
	}
	if len(ciphertext) != ctB {
		return pqc.ErrInvalidCiphertext
	}
	if len(sharedKey) != SharedKeySize {
		return pqc.ErrShortBuffer
	}
	var ctLocal [maxCTBytes]byte
	copy(ctLocal[:ctB], ciphertext)
	ctIn := ctLocal[:ctB]
	snap := decapKeySnap{g: sk.g, cbits: sk.cbits, s: sk.s}

	var ssBuf [SharedKeySize]byte
	secretmem.Do(func() {
		decapsCore(sk.params, &ssBuf, ctIn, &snap)
	})
	copy(sharedKey, ssBuf[:])
	subtleext.ClearU16(snap.g[:])
	subtleext.ClearBytes(snap.s[:])
	subtleext.Clear32(&ssBuf)
	subtleext.ClearBytes(ctLocal[:])
	return nil
}

// Destroy wipes private key material and marks sk unusable.
func (sk *PrivateKey) Destroy() {
	if sk == nil {
		return
	}
	sk.mu.Lock()
	defer sk.mu.Unlock()
	if sk.destroyed || sk.pub == nil {
		return
	}
	subtleext.Clear32(&sk.seed)
	subtleext.ClearU16(sk.g[:])
	subtleext.ClearBytes(sk.cbits)
	subtleext.ClearBytes(sk.s[:])
	subtleext.ClearBytes(sk.raw)
	sk.destroyed = true
}

func (sk *PrivateKey) isAlive() bool {
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	return !sk.destroyed && sk.pub != nil
}

// Equal compares two private keys in constant time without lock-order deadlocks.
func (sk *PrivateKey) Equal(x crypto.PrivateKey) bool {
	other, ok := x.(*PrivateKey)
	if !ok || sk == nil || other == nil {
		return false
	}
	if sk == other {
		return sk.isAlive()
	}
	a, idA, okA := sk.copyRawSnapshot()
	b, idB, okB := other.copyRawSnapshot()
	defer subtleext.ClearBytes(a)
	defer subtleext.ClearBytes(b)
	return okA && okB && idA == idB && len(a) == len(b) && subtleext.EqualBytes(a, b) == 1
}

func (sk *PrivateKey) copyRawSnapshot() ([]byte, uint8, bool) {
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed || sk.pub == nil {
		return nil, 0, false
	}
	cp := make([]byte, len(sk.raw))
	copy(cp, sk.raw)
	return cp, sk.params.id, true
}
