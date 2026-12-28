package voleith

import (
	"crypto/sha3"
	"crypto/subtle"
	"encoding/binary"
	"runtime"

	"gosuda.org/pqc/exp/internal/subtleext"
)

const (
	domGGMPRG = "gosuda.pqc.exp.voleith.v1.prg"
	domGGMCom = "gosuda.pqc.exp.voleith.v1.com"
	domLeaf   = "gosuda.pqc.exp.voleith.v1.leaf"
	domHCom   = "gosuda.pqc.exp.voleith.v1.hcom"
	domChall1 = "gosuda.pqc.exp.voleith.v1.c1"
	domChall2 = "gosuda.pqc.exp.voleith.v1.c2"
)

// Config defines the VOLEitH parameters for a signature scheme.
type Config struct {
	Field       Field
	Depths      []uint8 // GGM tree depths summing to Field.Bits()
	WitnessBits uint32  // Number of witness bits (must be multiple of 8)
}

func (c Config) secBytes() int {
	sec, _, _ := voleFieldByteSizes(int(c.Field.deg), int(c.Field.words))
	return sec
}

func (c Config) comBytes() int {
	_, com, _ := voleFieldByteSizes(int(c.Field.deg), int(c.Field.words))
	return com
}

func (c Config) witnessBytes() int   { return int(c.WitnessBits) >> 3 }
func (c Config) totalVoleBits() int  { return int(c.WitnessBits) + c.Field.Bits() }
func (c Config) totalVoleBytes() int { return c.totalVoleBits() >> 3 }

func (c Config) proofLayout() (voleProofLayout, bool) {
	sumDepths, ok := voleSumDepths(c.Depths, c.Field.Bits())
	if !ok || c.WitnessBits > voleMaxWitnessBits {
		return voleProofLayout{}, false
	}
	return voleComputeProofLayout(voleConfigSpec{
		deg: int32(c.Field.deg), words: int32(c.Field.words),
		witnessBits: int32(c.WitnessBits), numTrees: int32(len(c.Depths)), sumDepths: int32(sumDepths), //nolint:gosec // bounded by voleMaxTrees and voleMaxFieldBits
	})
}

// ProofSize returns the exact byte length of a serialized VOLEitH + QuickSilver proof.
func (c Config) ProofSize() int {
	lay, _ := c.proofLayout()
	return int(lay.proofSize)
}

// ProveInput bundles the message digest, per-signature randomness, and secret witness bytes.
type ProveInput struct {
	Mu, Rho, Witness []byte
}

// ProverState holds authenticated witness bits and QuickSilver accumulators for a prover.
type ProverState struct {
	Field                Field
	W                    []byte // witness bytes
	VTags                []Elem // VTags[bit] in GF(2^lambda) for bit 0..WitnessBits-1
	MaskU, MaskV, A1, A0 Elem
	chiXOF               *sha3.SHAKE
	failed               bool
}

// VerifierState holds authenticated VOLE tags Q = w*Delta ^ V and QuickSilver accumulator.
type VerifierState struct {
	Field              Field
	Delta, MaskQ, QAcc Elem
	QTags              []Elem // QTags[bit] in GF(2^lambda) for bit 0..WitnessBits-1
	chiXOF             *sha3.SHAKE
	failed             bool
}

// MarkFailed records a fail-closed circuit or bounds error on the prover state.
func (ps *ProverState) MarkFailed() {
	if ps != nil {
		ps.failed = true
	}
}

// Failed reports whether the prover state recorded any bounds or circuit failure.
func (ps *ProverState) Failed() bool { return ps == nil || ps.failed }

// MarkFailed records a fail-closed circuit or bounds error on the verifier state.
func (vs *VerifierState) MarkFailed() {
	if vs != nil {
		vs.failed = true
	}
}

// Failed reports whether the verifier state recorded any bounds or circuit failure.
func (vs *VerifierState) Failed() bool { return vs == nil || vs.failed }

// ValTag is a prover's authenticated element in GF(2^lambda) (Val * Delta ^ Tag == Q).
type ValTag struct{ Val, Tag Elem }

func readChallengeElem(f Field, xof *sha3.SHAKE) Elem {
	var buf [32]byte
	_, _ = xof.Read(buf[:f.BytesLen()])
	return f.FromBytes(buf[:])
}

// NextChallenge draws the next random GF(2^lambda) batching coefficient chi.
func (ps *ProverState) NextChallenge() Elem { return readChallengeElem(ps.Field, ps.chiXOF) }

// NextChallenge draws the matching GF(2^lambda) batching coefficient chi on the verifier.
func (vs *VerifierState) NextChallenge() Elem { return readChallengeElem(vs.Field, vs.chiXOF) }

// WitnessByteOK returns the prover's authenticated byte at byteIdx and marks failed on error.
func (ps *ProverState) WitnessByteOK(byteIdx int) (ValTag, bool) {
	if ps == nil {
		return ValTag{}, false
	}
	lo, hi, ok := voleWitnessByteSpan(byteIdx, len(ps.VTags))
	if !ok || byteIdx >= len(ps.W) {
		ps.MarkFailed()
		return ValTag{}, false
	}
	var tags [8]Elem
	copy(tags[:], ps.VTags[lo:hi])
	return ValTag{Val: ps.Field.EmbedByte(ps.W[byteIdx]), Tag: ps.Field.LiftBits(tags)}, true
}

// WitnessByte returns the prover's authenticated byte at byteIdx, marking failed if out of bounds.
func (ps *ProverState) WitnessByte(byteIdx int) ValTag { vt, _ := ps.WitnessByteOK(byteIdx); return vt }

// WitnessByteOK returns the verifier's authenticated byte tag at byteIdx and marks failed on error.
func (vs *VerifierState) WitnessByteOK(byteIdx int) (Elem, bool) {
	if vs == nil {
		return Elem{}, false
	}
	lo, hi, ok := voleWitnessByteSpan(byteIdx, len(vs.QTags))
	if !ok {
		vs.MarkFailed()
		return Elem{}, false
	}
	var tags [8]Elem
	copy(tags[:], vs.QTags[lo:hi])
	return vs.Field.LiftBits(tags), true
}

// WitnessByte returns the verifier's authenticated byte tag at byteIdx, marking failed if out of bounds.
func (vs *VerifierState) WitnessByte(byteIdx int) Elem { q, _ := vs.WitnessByteOK(byteIdx); return q }

// AddQuad accumulates prover's QuickSilver check for X*Y + Z == 0.
func (ps *ProverState) AddQuad(x, y, z ValTag) {
	chi := ps.NextChallenge()
	f := ps.Field
	t1 := f.Add(f.Add(f.Mul(x.Val, y.Tag), f.Mul(y.Val, x.Tag)), z.Tag)
	t0 := f.Mul(x.Tag, y.Tag)
	ps.A1 = f.Add(ps.A1, f.Mul(chi, t1))
	ps.A0 = f.Add(ps.A0, f.Mul(chi, t0))
}

// AddQuad accumulates verifier's QuickSilver check for X*Y + Z == 0.
func (vs *VerifierState) AddQuad(xq, yq, zq Elem) {
	chi := vs.NextChallenge()
	f := vs.Field
	q := f.Add(f.Mul(xq, yq), f.Mul(zq, vs.Delta))
	vs.QAcc = f.Add(vs.QAcc, f.Mul(chi, q))
}

// AddLinear accumulates prover's QuickSilver check for Z == 0 at degree 2 in Delta
// (equivalent to AddQuad(0, 0, Z): Q_z * Delta = (Z.Val * Delta^2) ^ (Z.Tag * Delta)).
func (ps *ProverState) AddLinear(z ValTag) {
	chi := ps.NextChallenge()
	ps.A1 = ps.Field.Add(ps.A1, ps.Field.Mul(chi, z.Tag))
}

// AddLinear accumulates verifier's QuickSilver check for Z == 0 at degree 2 in Delta.
func (vs *VerifierState) AddLinear(zq Elem) {
	chi := vs.NextChallenge()
	vs.QAcc = vs.Field.Add(vs.QAcc, vs.Field.Mul(chi, vs.Field.Mul(zq, vs.Delta)))
}

type ggmTree struct {
	depth       int
	nodes, coms [][]byte
}

type ggmCtx struct {
	sec, comLen int
	iv          []byte
}

type nodeHashKey struct {
	dom          string
	treeIdx, idx int32
}

func wipeByteSlices(ss [][]byte) {
	for _, s := range ss {
		subtleext.ClearBytes(s)
	}
}

func (g ggmCtx) hashNode(dst, in []byte, k nodeHashKey) {
	var meta [8]byte
	binary.BigEndian.PutUint32(meta[0:4], uint32(k.treeIdx)) //nolint:gosec // small tree index
	binary.BigEndian.PutUint32(meta[4:8], uint32(k.idx))     //nolint:gosec // small node/leaf index
	xof := sha3.NewSHAKE256()
	_, _ = xof.Write([]byte(k.dom))
	_, _ = xof.Write(g.iv)
	_, _ = xof.Write(meta[:])
	_, _ = xof.Write(in)
	_, _ = xof.Read(dst)
}

func (g ggmCtx) expandTreeInterior(nodes [][]byte, treeIdx, nLeaves int) bool {
	var pairBuf [64]byte
	defer subtleext.ClearBytes(pairBuf[:])
	for idx := 1; idx < nLeaves; idx++ {
		if nodes[idx] == nil {
			continue
		}
		left, right, childOK := voleNodeChildrenBounds(idx, nLeaves)
		if !childOK {
			return false
		}
		g.hashNode(pairBuf[:2*g.sec], nodes[idx], nodeHashKey{domGGMPRG, int32(treeIdx), int32(idx)}) //nolint:gosec // bounded tree/node indices
		nodes[left] = append([]byte(nil), pairBuf[:g.sec]...)
		nodes[right] = append([]byte(nil), pairBuf[g.sec:2*g.sec]...)
	}
	return true
}

func (g ggmCtx) buildTree(treeIdx, depth int, root []byte) (ggmTree, bool) {
	nLeaves, totalNodes, ok := voleTreeBounds(depth)
	if !ok || len(root) != g.sec || g.sec <= 0 || g.sec > 32 {
		return ggmTree{}, false
	}
	nodes := make([][]byte, totalNodes)
	nodes[1] = append([]byte(nil), root...)
	if !g.expandTreeInterior(nodes, treeIdx, nLeaves) {
		wipeByteSlices(nodes)
		return ggmTree{}, false
	}
	coms := make([][]byte, nLeaves)
	for leaf := range nLeaves {
		nodeIdx, leafOK := voleLeafNodeIndex(leaf, nLeaves)
		if !leafOK {
			wipeByteSlices(nodes)
			return ggmTree{}, false
		}
		com := make([]byte, g.comLen)
		g.hashNode(com, nodes[nodeIdx], nodeHashKey{domGGMCom, int32(treeIdx), int32(leaf)}) //nolint:gosec // bounded tree/leaf indices
		coms[leaf] = com
	}
	return ggmTree{depth: depth, nodes: nodes, coms: coms}, true
}

func xorSlice(dst, src []byte) {
	for i := range dst {
		dst[i] ^= src[i]
	}
}

func allocByteCols(depth, voleB int) [][]byte {
	cols := make([][]byte, depth)
	for b := range depth {
		cols[b] = make([]byte, voleB)
	}
	return cols
}

func (g ggmCtx) treeVoleProver(cfg Config, tIdx int, tr ggmTree) (u []byte, vCols [][]byte, ok bool) {
	voleB := cfg.totalVoleBytes()
	nLeaves, _, boundsOK := voleTreeBounds(tr.depth)
	if !boundsOK || voleB <= 0 {
		return nil, nil, false
	}
	u = make([]byte, voleB)
	vCols = allocByteCols(tr.depth, voleB)
	leafBuf := make([]byte, voleB)
	defer subtleext.ClearBytes(leafBuf)
	for leaf := range nLeaves {
		nodeIdx, leafOK := voleLeafNodeIndex(leaf, nLeaves)
		if !leafOK || nodeIdx >= len(tr.nodes) || len(tr.nodes[nodeIdx]) != g.sec {
			subtleext.ClearBytes(u)
			wipeByteSlices(vCols)
			return nil, nil, false
		}
		g.hashNode(leafBuf, tr.nodes[nodeIdx], nodeHashKey{domLeaf, int32(tIdx), int32(leaf)}) //nolint:gosec // bounded tree/leaf indices
		xorSlice(u, leafBuf)
		xorLeafIntoCols(vCols, leafBuf, leaf)
	}
	return u, vCols, true
}

func transposeVoleCols(cols [][]byte, fieldBits, totalBits int) []Elem {
	if len(cols) != fieldBits || totalBits < 0 {
		return nil
	}
	needBytes := (totalBits + 7) >> 3
	out := make([]Elem, totalBits)
	for colIdx, col := range cols {
		word, bitOff, ok := voleColWordBit(colIdx, fieldBits)
		if !ok || len(col) < needBytes {
			clearElems(out)
			return nil
		}
		bitMask := uint64(1) << uint(bitOff)
		for bit := range totalBits {
			bVal := uint64((col[bit>>3] >> uint(bit&7)) & 1)
			out[bit][word] |= (uint64(0) - bVal) & bitMask
		}
	}
	return out
}

func computeHCom(sec int, iv []byte, trees []ggmTree) []byte {
	h := sha3.NewSHAKE256()
	_, _ = h.Write([]byte(domHCom))
	_, _ = h.Write(iv)
	for _, tr := range trees {
		for _, c := range tr.coms {
			_, _ = h.Write(c)
		}
	}
	out := make([]byte, 2*sec)
	_, _ = h.Read(out)
	return out
}

type chall1In struct {
	mu, hCom, dCorr, iv []byte
	corrs               [][]byte
}

func computeChall1(in chall1In) *sha3.SHAKE {
	xof := sha3.NewSHAKE256()
	_, _ = xof.Write([]byte(domChall1))
	_, _ = xof.Write(in.mu)
	_, _ = xof.Write(in.hCom)
	for _, c := range in.corrs {
		_, _ = xof.Write(c)
	}
	_, _ = xof.Write(in.dCorr)
	_, _ = xof.Write(in.iv)
	return xof
}

type chall2In struct{ chall1Seed, dCorr, a1Bytes, a0Bytes []byte }

func computeChall2(sec int, in chall2In) []byte {
	out := make([]byte, sec)
	xof := sha3.NewSHAKE256()
	_, _ = xof.Write([]byte(domChall2))
	_, _ = xof.Write(in.chall1Seed)
	_, _ = xof.Write(in.dCorr)
	_, _ = xof.Write(in.a1Bytes)
	_, _ = xof.Write(in.a0Bytes)
	_, _ = xof.Read(out)
	return out
}

func extractTreeDeltaChecked(deltaBytes []byte, bitOff, depth int) (int, bool) {
	if !validVoleDepth(depth) {
		return 0, false
	}
	totalBits := len(deltaBytes) * 8
	val := 0
	for b := range depth {
		byteIdx, bitPos, ok := voleBitBytePos(bitOff+b, totalBits)
		if !ok {
			return 0, false
		}
		val |= int((deltaBytes[byteIdx]>>uint(bitPos))&1) << uint(b)
	}
	return val, true
}

func openGGMPathChecked(tr ggmTree, hiddenLeaf int, dst []byte) ([]byte, bool) {
	nLeaves, _, ok := voleTreeBounds(tr.depth)
	if !ok {
		return nil, false
	}
	cur, leafOK := voleLeafNodeIndex(hiddenLeaf, nLeaves)
	if !leafOK {
		return nil, false
	}
	for range tr.depth {
		sib := cur ^ 1
		if sib < 0 || sib >= len(tr.nodes) || len(tr.nodes[sib]) == 0 {
			return nil, false
		}
		dst = append(dst, tr.nodes[sib]...)
		cur >>= 1
	}
	return dst, true
}

type treeOpen struct {
	tIdx, depth, hidden  int
	pathBytes, hiddenCom []byte
}

func (g ggmCtx) reconstructTreeAndVole(cfg Config, op treeOpen) (coms [][]byte, qCols [][]byte, ok bool) {
	nLeaves, totalNodes, boundsOK := voleTreeBounds(op.depth)
	if !boundsOK || g.sec <= 0 || g.sec > 32 {
		return nil, nil, false
	}
	nodes := make([][]byte, totalNodes)
	if !g.seedReconstructedPath(nodes, op, nLeaves) || !g.expandTreeInterior(nodes, op.tIdx, nLeaves) {
		return nil, nil, false
	}
	return g.collectReconstructedLeaves(cfg, op, nodes, nLeaves)
}

func (g ggmCtx) seedReconstructedPath(nodes [][]byte, op treeOpen, nLeaves int) bool {
	cur, leafOK := voleLeafNodeIndex(op.hidden, nLeaves)
	if !leafOK {
		return false
	}
	for level := range op.depth {
		lo, hi, spanOK := volePathLevelSpan(level, op.depth, g.sec)
		sib := cur ^ 1
		if !spanOK || hi > len(op.pathBytes) || sib < 0 || sib >= len(nodes) {
			return false
		}
		nodes[sib] = op.pathBytes[lo:hi]
		cur >>= 1
	}
	return true
}

func (g ggmCtx) collectReconstructedLeaves(cfg Config, op treeOpen, nodes [][]byte, nLeaves int) (coms [][]byte, qCols [][]byte, ok bool) {
	voleB := cfg.totalVoleBytes()
	if voleB <= 0 {
		return nil, nil, false
	}
	coms = make([][]byte, nLeaves)
	qCols = allocByteCols(op.depth, voleB)
	leafBuf := make([]byte, voleB)
	for leaf := range nLeaves {
		if leaf == op.hidden {
			coms[leaf] = op.hiddenCom
			continue
		}
		nodeIdx, nodeOK := voleLeafNodeIndex(leaf, nLeaves)
		if !nodeOK || nodeIdx >= len(nodes) || len(nodes[nodeIdx]) != g.sec {
			return nil, nil, false
		}
		com := make([]byte, g.comLen)
		g.hashNode(com, nodes[nodeIdx], nodeHashKey{domGGMCom, int32(op.tIdx), int32(leaf)}) //nolint:gosec // bounded tree/leaf indices
		coms[leaf] = com
		g.hashNode(leafBuf, nodes[nodeIdx], nodeHashKey{domLeaf, int32(op.tIdx), int32(leaf)}) //nolint:gosec // bounded tree/leaf indices
		xorLeafIntoCols(qCols, leafBuf, leaf^op.hidden)
	}
	return coms, qCols, true
}

func xorLeafIntoCols(qCols [][]byte, leafBuf []byte, diff int) {
	for b := range qCols {
		if (diff>>b)&1 == 1 {
			xorSlice(qCols[b], leafBuf)
		}
	}
}

// Prove executes VOLEitH commitment + QuickSilver constraint evaluation via evalFn
// and returns the serialized non-interactive ZK proof, or nil on any bounds/circuit failure.
func Prove(cfg Config, in ProveInput, evalFn func(*ProverState)) []byte {
	lay, ok := cfg.proofLayout()
	if !ok || evalFn == nil || len(in.Witness) != int(lay.witnessBytes) {
		return nil
	}
	iv, trees, u0, corrs, vCols := setupProverTrees(cfg, in.Rho)
	if u0 == nil {
		return nil
	}
	defer wipeProverTemps(u0, corrs, vCols, trees)
	return proveWithSetup(cfg, in, proverTreeSetup{lay, iv, u0, trees, corrs, vCols}, evalFn)
}

func proveWithSetup(cfg Config, in ProveInput, setup proverTreeSetup, evalFn func(*ProverState)) []byte {
	sec := int(setup.lay.secBytes)
	hCom := computeHCom(sec, setup.iv, setup.trees)
	// Commit witness correction dCorr = witness ^ u0 BEFORE deriving QuickSilver batching challenges.
	dCorr := make([]byte, setup.lay.witnessBytes)
	for i := range dCorr {
		dCorr[i] = in.Witness[i] ^ setup.u0[i]
	}
	chall1 := computeChall1(chall1In{mu: in.Mu, hCom: hCom, corrs: setup.corrs, dCorr: dCorr, iv: setup.iv})
	var chall1Seed [32]byte
	defer subtleext.ClearBytes(chall1Seed[:])
	_, _ = chall1.Read(chall1Seed[:sec])

	vAll := transposeVoleCols(setup.vCols, cfg.Field.Bits(), int(setup.lay.totalVoleBits))
	defer clearElems(vAll)
	maskU, okM := extractMaskUChecked(cfg, setup.u0)
	if len(vAll) != int(setup.lay.totalVoleBits) || !okM {
		return nil
	}
	ps := &ProverState{
		Field: cfg.Field, W: in.Witness, VTags: vAll[:cfg.WitnessBits],
		MaskU: maskU, MaskV: cfg.Field.LiftPowerBasis(vAll[cfg.WitnessBits:]), chiXOF: chall1,
	}
	defer wipeProverState(ps)
	evalFn(ps)
	if ps.Failed() {
		return nil
	}
	return setup.finalizeProof(cfg, dCorr, chall1Seed[:sec], ps)
}

func (setup proverTreeSetup) finalizeProof(cfg Config, dCorr, chall1Seed []byte, ps *ProverState) []byte {
	sec := int(setup.lay.secBytes)
	var a1Buf, a0Buf [32]byte
	defer subtleext.ClearBytes(a1Buf[:])
	defer subtleext.ClearBytes(a0Buf[:])
	cfg.Field.PutBytes(a1Buf[:sec], cfg.Field.Add(ps.A1, ps.MaskU))
	cfg.Field.PutBytes(a0Buf[:sec], cfg.Field.Add(ps.A0, ps.MaskV))
	chall2 := computeChall2(sec, chall2In{chall1Seed, dCorr, a1Buf[:sec], a0Buf[:sec]})
	return packProof(cfg, proofParts{
		iv: setup.iv, dCorr: dCorr, corrs: setup.corrs, a1Bytes: a1Buf[:sec], chall2: chall2, trees: setup.trees,
	})
}

//go:noinline
func wipeProverState(ps *ProverState) {
	if ps == nil {
		return
	}
	ps.MaskU, ps.MaskV, ps.A1, ps.A0 = Elem{}, Elem{}, Elem{}, Elem{}
	runtime.KeepAlive(ps)
}

type proverTreeSetup struct {
	lay          voleProofLayout
	iv, u0       []byte
	trees        []ggmTree
	corrs, vCols [][]byte
}

func setupProverTrees(cfg Config, rho []byte) (iv []byte, trees []ggmTree, u0 []byte, corrs, vCols [][]byte) {
	lay, ok := cfg.proofLayout()
	if !ok {
		return nil, nil, nil, nil, nil
	}
	xof := sha3.NewSHAKE256()
	defer xof.Reset()
	_, _ = xof.Write(rho)
	iv = make([]byte, lay.secBytes)
	_, _ = xof.Read(iv)
	g := ggmCtx{sec: int(lay.secBytes), comLen: int(lay.comBytes), iv: iv}

	trees = make([]ggmTree, len(cfg.Depths))
	corrs = make([][]byte, 0, len(cfg.Depths)-1)
	vCols = make([][]byte, 0, cfg.Field.Bits())
	rootBuf := make([]byte, lay.secBytes)
	defer subtleext.ClearBytes(rootBuf)

	for tIdx, dU8 := range cfg.Depths {
		_, _ = xof.Read(rootBuf)
		tr, treeOK := g.buildTree(tIdx, int(dU8), rootBuf)
		if !treeOK {
			wipeProverTemps(u0, corrs, vCols, trees)
			return nil, nil, nil, nil, nil
		}
		trees[tIdx] = tr
		uT, cols, voleOK := g.treeVoleProver(cfg, tIdx, tr)
		if !voleOK {
			wipeProverTemps(u0, corrs, vCols, trees)
			return nil, nil, nil, nil, nil
		}
		if tIdx == 0 {
			u0 = uT
		} else {
			xorSlice(uT, u0)
			corrs = append(corrs, uT)
		}
		vCols = append(vCols, cols...)
	}
	return iv, trees, u0, corrs, vCols
}

func extractMaskUChecked(cfg Config, u0 []byte) (Elem, bool) {
	lo, hi, ok := voleExtractMaskBounds(cfg.witnessBytes(), len(u0), cfg.secBytes())
	if !ok {
		return Elem{}, false
	}
	return cfg.Field.FromBytes(u0[lo:hi]), true
}

func extractMaskU(cfg Config, u0 []byte) Elem {
	e, _ := extractMaskUChecked(cfg, u0)
	return e
}

type proofParts struct {
	iv, dCorr, a1Bytes, chall2 []byte
	corrs                      [][]byte
	trees                      []ggmTree
}

func (p proofParts) appendTreeOpening(lay voleProofLayout, tr ggmTree, bitOff int, out []byte) ([]byte, bool) {
	hidden, hOK := extractTreeDeltaChecked(p.chall2, bitOff, tr.depth)
	if !hOK || hidden < 0 || hidden >= len(tr.coms) || len(tr.coms[hidden]) != int(lay.comBytes) {
		return nil, false
	}
	return openGGMPathChecked(tr, hidden, append(out, tr.coms[hidden]...))
}

func packProof(cfg Config, p proofParts) []byte {
	lay, ok := cfg.proofLayout()
	if !ok || len(p.trees) != len(cfg.Depths) {
		return nil
	}
	out := append(append(make([]byte, 0, lay.proofSize), p.iv...), p.dCorr...)
	for _, c := range p.corrs {
		out = append(out, c...)
	}
	out = append(append(out, p.a1Bytes...), p.chall2...)
	bitOff := 0
	for _, tr := range p.trees {
		var openOK bool
		out, openOK = p.appendTreeOpening(lay, tr, bitOff, out)
		if !openOK {
			return nil
		}
		bitOff += tr.depth
	}
	if len(out) != int(lay.proofSize) {
		return nil
	}
	return out
}

func wipeProverTemps(u0 []byte, corrs, vCols [][]byte, trees []ggmTree) {
	subtleext.ClearBytes(u0)
	wipeByteSlices(corrs)
	wipeByteSlices(vCols)
	for _, tr := range trees {
		wipeByteSlices(tr.nodes)
	}
}

type parsedProof struct {
	iv, dCorr, a1Bytes, chall2, openData []byte
	corrs                                [][]byte
}

func parseProof(cfg Config, lay voleProofLayout, proof []byte) parsedProof {
	corrs := make([][]byte, len(cfg.Depths)-1)
	off := int(lay.corrsOff)
	voleBytes := int(lay.totalVoleBytes)
	for i := range corrs {
		corrs[i] = proof[off : off+voleBytes]
		off += voleBytes
	}
	return parsedProof{
		iv: proof[lay.ivOff:lay.dCorrOff], dCorr: proof[lay.dCorrOff:lay.corrsOff], corrs: corrs,
		a1Bytes: proof[lay.a1Off:lay.chall2Off], chall2: proof[lay.chall2Off:lay.openOff], openData: proof[lay.openOff:lay.proofSize],
	}
}

// Verify checks a serialized VOLEitH + QuickSilver proof against mu using evalFn.
func Verify(cfg Config, mu, proof []byte, evalFn func(*VerifierState)) bool {
	lay, ok := cfg.proofLayout()
	if !ok || evalFn == nil || len(proof) != int(lay.proofSize) {
		return false
	}
	pp := parseProof(cfg, lay, proof)
	hCom, qCols, openOK := reconstructAllTrees(cfg, pp)
	if !openOK || !applyWitnessCorrection(qCols, pp.chall2, pp.dCorr) {
		return false
	}
	chall1 := computeChall1(chall1In{mu: mu, hCom: hCom, corrs: pp.corrs, dCorr: pp.dCorr, iv: pp.iv})
	var chall1Seed [32]byte
	_, _ = chall1.Read(chall1Seed[:lay.secBytes])
	qAll := transposeVoleCols(qCols, cfg.Field.Bits(), int(lay.totalVoleBits))
	if len(qAll) != int(lay.totalVoleBits) {
		return false
	}
	vs := &VerifierState{
		Field: cfg.Field, Delta: cfg.Field.FromBytes(pp.chall2), QTags: qAll[:cfg.WitnessBits],
		MaskQ: cfg.Field.LiftPowerBasis(qAll[cfg.WitnessBits:]), chiXOF: chall1,
	}
	evalFn(vs)
	if vs.Failed() {
		return false
	}
	return verifyChall2(cfg, pp, chall1Seed[:lay.secBytes], vs)
}

func verifyChall2(cfg Config, pp parsedProof, chall1Seed []byte, vs *VerifierState) bool {
	sec := len(chall1Seed)
	a1Tilde := cfg.Field.FromBytes(pp.a1Bytes)
	a0Tilde := cfg.Field.Add(cfg.Field.Add(vs.QAcc, vs.MaskQ), cfg.Field.Mul(a1Tilde, vs.Delta))
	var a0Buf [32]byte
	cfg.Field.PutBytes(a0Buf[:sec], a0Tilde)
	wantChall2 := computeChall2(sec, chall2In{chall1Seed, pp.dCorr, pp.a1Bytes, a0Buf[:sec]})
	return subtle.ConstantTimeCompare(pp.chall2, wantChall2) == 1
}

type treeReconstructor struct {
	cfg Config
	g   ggmCtx
	pp  parsedProof
}

func (tr treeReconstructor) reconstructOne(tIdx, bitOff, off int) (coms, cols [][]byte, nextOff int, ok bool) {
	d := int(tr.cfg.Depths[tIdx])
	span, okS := voleOpenEntryBounds(voleOpenCursor{
		off: int32(off), depth: int32(d), secBytes: int32(tr.g.sec), comBytes: int32(tr.g.comLen), openLen: int32(len(tr.pp.openData)), //nolint:gosec // bounded by verified proof layout
	})
	hidden, okH := extractTreeDeltaChecked(tr.pp.chall2, bitOff, d)
	if !okS || !okH {
		return nil, nil, 0, false
	}
	coms, cols, okT := tr.g.reconstructTreeAndVole(tr.cfg, treeOpen{
		tIdx: tIdx, depth: d, hidden: hidden,
		pathBytes: tr.pp.openData[span.pathLo:span.pathHi], hiddenCom: tr.pp.openData[span.comLo:span.comHi],
	})
	if !okT || (tIdx > 0 && (tIdx-1 >= len(tr.pp.corrs) || !applyTreeCorr(cols, tr.pp.corrs[tIdx-1], hidden))) {
		return nil, nil, 0, false
	}
	return coms, cols, int(span.nextOff), true
}

func reconstructAllTrees(cfg Config, pp parsedProof) ([]byte, [][]byte, bool) {
	g := ggmCtx{sec: cfg.secBytes(), comLen: cfg.comBytes(), iv: pp.iv}
	if g.sec <= 0 || g.comLen <= 0 {
		return nil, nil, false
	}
	hComXOF := sha3.NewSHAKE256()
	_, _ = hComXOF.Write([]byte(domHCom))
	_, _ = hComXOF.Write(pp.iv)

	rec := treeReconstructor{cfg: cfg, g: g, pp: pp}
	qCols := make([][]byte, 0, cfg.Field.Bits())
	bitOff, off := 0, 0
	for tIdx, dU8 := range cfg.Depths {
		coms, cols, nextOff, ok := rec.reconstructOne(tIdx, bitOff, off)
		if !ok {
			return nil, nil, false
		}
		for _, c := range coms {
			_, _ = hComXOF.Write(c)
		}
		qCols = append(qCols, cols...)
		bitOff += int(dU8)
		off = nextOff
	}
	hCom := make([]byte, 2*g.sec)
	_, _ = hComXOF.Read(hCom)
	return hCom, qCols, true
}

func applyTreeCorr(cols [][]byte, corr []byte, hidden int) bool {
	for b := range cols {
		if len(cols[b]) != len(corr) {
			return false
		}
		if (hidden>>uint(b))&1 == 1 {
			xorSlice(cols[b], corr)
		}
	}
	return true
}

func applyWitnessCorrection(qCols [][]byte, chall2, dCorr []byte) bool {
	totalBits := len(chall2) * 8
	for bitPos, col := range qCols {
		byteIdx, bitOff, ok := voleBitBytePos(bitPos, totalBits)
		if !ok || len(col) < len(dCorr) {
			return false
		}
		if (chall2[byteIdx]>>uint(bitOff))&1 == 1 {
			xorSlice(col[:len(dCorr)], dCorr)
		}
	}
	return true
}

// ClearValTags overwrites a slice of prover ValTag pairs with zeros and marks it live.
//
//go:noinline
func ClearValTags(s []ValTag) {
	clear(s)
	runtime.KeepAlive(s)
}

//go:noinline
func clearElems(e []Elem) {
	clear(e)
	runtime.KeepAlive(e)
}
