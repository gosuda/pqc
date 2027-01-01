package mceliece

import (
	"crypto"
	"crypto/rand"
	"crypto/subtle"
	"encoding/binary"
	"sync"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/entropy"
	"gosuda.org/pqc/internal/keccak"
	"gosuda.org/pqc/internal/secretmem"
	"gosuda.org/pqc/internal/slicealias"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/rng"
)

// PublicKey is an immutable Classic McEliece encapsulation key backed by a pointer-free
// (noscan) byte slice.
type PublicKey struct {
	params Parameters
	raw    []byte // pointer-free noscan buffer of length params.pkBytes
	ok     bool
}

// ImportPublicKey parses and validates a Classic McEliece public key.
func (params Parameters) ImportPublicKey(encoding []byte) (*PublicKey, error) {
	if !params.valid() {
		return nil, pqc.ErrInvalidInput
	}
	mt, rowB, rem, ok := validateMcEliecePKLenCore(params.id, len(encoding))
	if !ok || len(encoding) != params.pkBytes {
		return nil, pqc.ErrInvalidKey
	}
	if rem != 0 && rowB > 0 {
		padMask := byte(0xFF) << uint8(rem&7)
		cur := encoding
		for range mt {
			if len(cur) < rowB {
				return nil, pqc.ErrInvalidKey
			}
			if cur[rowB-1]&padMask != 0 {
				return nil, pqc.ErrInvalidKey
			}
			cur = cur[rowB:]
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

// ExportRaw returns a fresh copy of the public key encoding.
func (pk *PublicKey) ExportRaw() ([]byte, error) {
	if pk == nil || !pk.ok {
		return nil, pqc.ErrInvalidKey
	}
	out := make([]byte, len(pk.raw))
	copy(out, pk.raw)
	return out, nil
}

// Equal reports whether pk and x represent the same public key.
func (pk *PublicKey) Equal(x crypto.PublicKey) bool {
	other, ok := x.(*PublicKey)
	if !ok || pk == nil || other == nil || !pk.ok || !other.ok || pk.params.id != other.params.id {
		return false
	}
	return subtle.ConstantTimeCompare(pk.raw, other.raw) == 1
}

// Encapsulate generates a fresh shared secret and ciphertext.
func (pk *PublicKey) Encapsulate() (sharedKey, ciphertext []byte, err error) {
	if pk == nil || !pk.ok {
		return nil, nil, pqc.ErrInvalidKey
	}
	sharedKey = make([]byte, SharedKeySize)
	ciphertext = make([]byte, pk.params.ctBytes)
	if err := pk.EncapsulateTo(sharedKey, ciphertext); err != nil {
		return nil, nil, err
	}
	return sharedKey, ciphertext, nil
}

// EncapsulateWithRNG encapsulates using only provider for randomness.
func (pk *PublicKey) EncapsulateWithRNG(provider rng.Provider) (sharedKey, ciphertext []byte, err error) {
	if pk == nil || !pk.ok {
		return nil, nil, pqc.ErrInvalidKey
	}
	var seed [EncapsSeedSize]byte
	defer subtleext.Clear32(&seed)
	if err := entropy.Fill(provider, seed[:]); err != nil {
		return nil, nil, err
	}
	sharedKey = make([]byte, SharedKeySize)
	ciphertext = make([]byte, pk.params.ctBytes)
	pk.encapsFromSeed(sharedKey, ciphertext, &seed)
	return sharedKey, ciphertext, nil
}

// EncapsulateTo writes directly into non-overlapping exact-length output buffers.
func (pk *PublicKey) EncapsulateTo(sharedKey, ciphertext []byte) error {
	if pk == nil || !pk.ok {
		return pqc.ErrInvalidKey
	}
	if _, _, ok := validateMcElieceEncapLensCore(pk.params.id, len(sharedKey), len(ciphertext)); !ok {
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
	var ss [SharedKeySize]byte
	eSlice := eBytes[:nBytes]
	secretmem.Do(func() {
		sampleFixedWeightE(p, eSlice, seed)
		computeSyndrome(p, ciphertext, pk.raw, eSlice)
		hashSession(&ss, 1, eSlice, ciphertext)
	})
	copy(sharedKey, ss[:])
	subtleext.Clear32(&ss)
	subtleext.ClearBytes(eSlice)
}

// PrivateKey is a Classic McEliece decapsulation key.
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

// GenerateKeyWithRNG generates a key using only provider for randomness.
func GenerateKeyWithRNG(params Parameters, provider rng.Provider) (*PrivateKey, error) {
	if !params.valid() {
		return nil, pqc.ErrInvalidInput
	}
	var seed [SeedSize]byte
	defer subtleext.Clear32(&seed)
	if err := entropy.Fill(provider, seed[:]); err != nil {
		return nil, err
	}
	return params.ImportSeed(seed[:])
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

// ImportSeed derives a Classic McEliece keypair from a 32-byte seed using a temporary workspace.
func (params Parameters) ImportSeed(seed []byte) (*PrivateKey, error) {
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
	var genErr error
	secretmem.Do(func() {
		ws.mu.Lock()
		defer ws.mu.Unlock()
		if ws.closed {
			genErr = pqc.ErrKeyDestroyed
			return
		}
		defer ws.clearScratchLocked()
		genErr = ws.generateSeededLocked(seed, pkDst, skDst)
	})
	return genErr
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
	sk.mu.Lock()
	copy(sk.seed[:], seed)
	sk.hasSeed = true
	sk.mu.Unlock()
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
	var dupMask uint64
	for i := 1; i < len(sortBuf); i++ {
		dupMask |= uint64(1 ^ subtleext.IsNonZeroU64((sortBuf[i]>>16)^(sortBuf[i-1]>>16)))
	}
	unique := !subtleext.DeclassifyBool(dupMask != 0, "mceliece-keygen-singular-retry") // pqc:declassify=mceliece_keygen_singular_retry_independent
	return remPRG, unique, false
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
	if ws == nil {
		return fieldSampleSlices{}, false
	}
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
	if ws == nil {
		return false, true
	}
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

func takeCBitsSlice(skDst []byte, t, cbB int) ([]byte, bool) {
	_, cbTail, okOff := takeBytes(skDst, 40+2*t)
	cbitsSlice, _, okCB := takeBytes(cbTail, cbB)
	return cbitsSlice, cbB > 0 && okOff && okCB
}

// +checklocks:ws.mu
func (ws *Workspace) finalizeKeygenParts(in keygenFinalIn) error {
	if ws == nil {
		return pqc.ErrInvalidInput
	}
	p := ws.params
	q, t, cbB := p.q, p.t, p.cbitsBytes
	perm, _, ok1 := takeU16(ws.perm, q)
	sortA, ok2 := takeU64(ws.benes.sortA, q)
	gPoly, _, ok3 := takeU16(ws.gPoly, t)
	if q <= 0 || t <= 0 || !ok1 || !ok2 || !ok3 {
		return pqc.ErrInvalidInput
	}
	invertPermCT(perm, sortA)
	cbitsSlice, okCB := takeCBitsSlice(in.skDst, t, cbB)
	if !okCB {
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
	if ws == nil {
		return pqc.ErrInvalidInput
	}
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
	gfMask, t, ok := validateMcElieceGFParamsCore(p.id)
	if !ok || t <= 0 || t > maxT {
		return nil, false
	}
	for i := range t {
		if len(rem) < 2 {
			return nil, false
		}
		w := binary.LittleEndian.Uint16(rem[:2])
		if w&^gfMask != 0 {
			return nil, false
		}
		g[i] = w
		rem = rem[2:]
	}
	g[t] = 1
	return rem, true
}

func validSKRawSize(params Parameters, skRaw []byte) bool {
	skLay, ok := computeMcElieceSKLayoutCore(params.id, len(skRaw))
	sLen := params.n >> 3
	return ok && len(skRaw) == int(skLay.SEnd) && len(skRaw) >= 40 && params.t > 0 && params.t <= maxT && sLen > 0 && sLen <= maxNBytes && params.cbitsBytes > 0
}

func newPrivateKeyFromParts(params Parameters, skRaw []byte, pub *PublicKey) (*PrivateKey, error) {
	if !validSKRawSize(params, skRaw) {
		return nil, pqc.ErrInvalidKey
	}
	sLen, cbB := params.n>>3, params.cbitsBytes
	if sLen <= 0 || sLen > maxNBytes || cbB <= 0 || len(skRaw) < 40 {
		return nil, pqc.ErrInvalidKey
	}
	goppa := skRaw[40:]
	var g [maxT + 1]uint16
	defer subtleext.ClearU16(g[:])
	var rem []byte
	var ok bool
	secretmem.Do(func() {
		rem, ok = unpackGoppaPoly(&g, goppa, params)
	})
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
	sk := &PrivateKey{params: params, g: g, cbits: make([]byte, cbB), raw: make([]byte, params.skBytes), pub: pub}
	copy(sk.raw, skRaw)
	copy(sk.cbits, cbPart)
	copy(sk.s[:], sPart)
	return sk, nil
}

// ImportExpandedKey parses an expanded Classic McEliece private key paired with its public key,
// verifying PK/SK algebraic consistency via a 128-bit Freivalds check over GF(2) (<= 2^-128 false accept).
func (params Parameters) ImportExpandedKey(skEncoding, pkEncoding []byte) (*PrivateKey, error) {
	if !params.valid() {
		return nil, pqc.ErrInvalidInput
	}
	pub, err := params.ImportPublicKey(pkEncoding)
	if err != nil {
		return nil, err
	}
	sk, err := newPrivateKeyFromParts(params, skEncoding, pub)
	if err != nil {
		return nil, err
	}
	if !validCMask(params, skEncoding) || !sk.verifyExpandedConsistency(params, pub) {
		sk.Destroy()
		return nil, pqc.ErrInvalidKey
	}
	return sk, nil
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

// ExportSeed returns a fresh copy of the 32-byte input seed, or pqc.ErrNoSeed if loaded from expanded bytes.
func (sk *PrivateKey) ExportSeed() ([]byte, error) {
	out := make([]byte, SeedSize)
	if err := sk.seedTo(out); err != nil {
		return nil, err
	}
	return out, nil
}

// seedTo writes the 32-byte input seed into dst without allocating.
func (sk *PrivateKey) seedTo(dst []byte) error {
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

// ExportExpanded returns a fresh copy of the expanded Classic McEliece private key.
func (sk *PrivateKey) ExportExpanded() ([]byte, error) {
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

// Decapsulate recovers a shared secret from ciphertext.
func (sk *PrivateKey) Decapsulate(ciphertext []byte) ([]byte, error) {
	if sk == nil {
		return nil, pqc.ErrInvalidKey
	}
	ss := make([]byte, SharedKeySize)
	if err := sk.DecapsulateTo(ss, ciphertext); err != nil {
		subtleext.ClearBytes(ss)
		return nil, err
	}
	return ss, nil
}

func validateDecapLens(paramID uint8, ssLen, ctLen int) (int, error) {
	ssOK, ctOK, ctB := validateMcElieceDecapLensCore(paramID, ssLen, ctLen)
	if !ctOK {
		return 0, pqc.ErrInvalidCiphertext
	}
	if !ssOK {
		return 0, pqc.ErrShortBuffer
	}
	if ctB <= 0 || ctB > maxCTBytes || ctLen != ctB {
		return 0, pqc.ErrInvalidKey
	}
	return ctB, nil
}

// +checklocksread:sk.mu
func (sk *PrivateKey) validateDecapInputs(sharedKey, ciphertext []byte) (int, error) {
	if sk == nil {
		return 0, pqc.ErrInvalidKey
	}
	if sk.destroyed {
		return 0, pqc.ErrKeyDestroyed
	}
	if sk.pub == nil || !sk.params.valid() {
		return 0, pqc.ErrInvalidKey
	}
	return validateDecapLens(sk.params.id, len(sharedKey), len(ciphertext))
}

// DecapsulateTo decapsulates ciphertext in constant time using Goppa Berlekamp-Massey decoding.
func (sk *PrivateKey) DecapsulateTo(sharedKey, ciphertext []byte) error {
	if sk == nil {
		return pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	ctB, err := sk.validateDecapInputs(sharedKey, ciphertext)
	if err != nil {
		return err
	}
	if ctB <= 0 || ctB > maxCTBytes || len(ciphertext) != ctB {
		return pqc.ErrInvalidKey
	}
	// Commit the shared key only after the core has read all ciphertext, even in place.
	snap := decapKeySnap{g: sk.g, cbits: sk.cbits, s: sk.s}
	params := sk.params

	var ssBuf [SharedKeySize]byte
	secretmem.Do(func() {
		decapsCore(params, &ssBuf, ciphertext, &snap)
	})
	copy(sharedKey, ssBuf[:])
	subtleext.ClearU16(snap.g[:])
	subtleext.ClearBytes(snap.s[:])
	subtleext.Clear32(&ssBuf)
	return nil
}

// Destroy wipes private key material and marks sk unusable.
//
//go:noinline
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
	// Equal compares keys, not the two accepted encodings of the same pivots.
	if !sk.params.semiSys && len(cp) >= 40 {
		binary.LittleEndian.PutUint64(cp[32:40], systematicPivotMask)
	}
	return cp, sk.params.id, true
}
