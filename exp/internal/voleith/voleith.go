package voleith

import (
	"crypto/sha3"
	"crypto/subtle"
	"encoding/binary"
	"runtime"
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

func (c Config) secBytes() int       { return c.Field.BytesLen() }
func (c Config) comBytes() int       { return 2 * c.Field.BytesLen() }
func (c Config) witnessBytes() int   { return int(c.WitnessBits) / 8 }
func (c Config) totalVoleBits() int  { return int(c.WitnessBits) + c.Field.Bits() }
func (c Config) totalVoleBytes() int { return c.totalVoleBits() / 8 }

// ProofSize returns the exact byte length of a serialized VOLEitH + QuickSilver proof.
func (c Config) ProofSize() int {
	sec := c.secBytes()
	com := c.comBytes()
	voleB := c.totalVoleBytes()
	sumDepths := 0
	for _, d := range c.Depths {
		sumDepths += int(d)
	}
	// iv(sec) + dCorr(witnessBytes) + c_1..c_{tau-1}((tau-1)*voleB) + a1Tilde(sec) + chall2(sec) + tau*(com) + sumDepths*sec
	return sec + c.witnessBytes() + (len(c.Depths)-1)*voleB + sec + sec + len(c.Depths)*com + sumDepths*sec
}

// ProveInput bundles the message digest, per-signature randomness, and secret witness bytes.
type ProveInput struct {
	Mu      []byte
	Rho     []byte
	Witness []byte
}

// ProverState holds authenticated witness bits and QuickSilver accumulators for a prover.
type ProverState struct {
	Field  Field
	W      []byte // witness bytes
	VTags  []Elem // VTags[bit] in GF(2^lambda) for bit 0..WitnessBits-1
	MaskU  Elem
	MaskV  Elem
	A1     Elem
	A0     Elem
	chiXOF *sha3.SHAKE
}

// VerifierState holds authenticated VOLE tags Q = w*Delta ^ V and QuickSilver accumulator.
type VerifierState struct {
	Field  Field
	Delta  Elem
	QTags  []Elem // QTags[bit] in GF(2^lambda) for bit 0..WitnessBits-1
	MaskQ  Elem
	QAcc   Elem
	chiXOF *sha3.SHAKE
}

// ValTag is a prover's authenticated element in GF(2^lambda) (Val * Delta ^ Tag == Q).
type ValTag struct {
	Val Elem
	Tag Elem
}

// NextChallenge draws the next random GF(2^lambda) batching coefficient chi.
func (ps *ProverState) NextChallenge() Elem {
	var buf [32]byte
	_, _ = ps.chiXOF.Read(buf[:ps.Field.BytesLen()])
	return ps.Field.FromBytes(buf[:])
}

// NextChallenge draws the matching GF(2^lambda) batching coefficient chi on the verifier.
func (vs *VerifierState) NextChallenge() Elem {
	var buf [32]byte
	_, _ = vs.chiXOF.Read(buf[:vs.Field.BytesLen()])
	return vs.Field.FromBytes(buf[:])
}

// WitnessByte returns the prover's authenticated GF(2^lambda)-embedded byte at byteIdx.
func (ps *ProverState) WitnessByte(byteIdx int) ValTag {
	var tags [8]Elem
	copy(tags[:], ps.VTags[byteIdx*8:(byteIdx+1)*8])
	return ValTag{
		Val: ps.Field.EmbedByte(ps.W[byteIdx]),
		Tag: ps.Field.LiftBits(tags),
	}
}

// WitnessByte returns the verifier's authenticated GF(2^lambda)-embedded byte tag at byteIdx.
func (vs *VerifierState) WitnessByte(byteIdx int) Elem {
	var tags [8]Elem
	copy(tags[:], vs.QTags[byteIdx*8:(byteIdx+1)*8])
	return vs.Field.LiftBits(tags)
}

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
	depth int
	nodes [][]byte // heap-indexed 1..(2*N - 1)
	coms  [][]byte // leaf commitments 0..N-1
}

type ggmCtx struct {
	sec    int
	comLen int
	iv     []byte
}

func (g ggmCtx) buildTree(treeIdx, depth int, root []byte) ggmTree {
	nLeaves := 1 << depth
	nodes := make([][]byte, 2*nLeaves)
	nodes[1] = append([]byte(nil), root...)
	var pairBuf [64]byte
	defer clearBytes(pairBuf[:])
	for idx := 1; idx < nLeaves; idx++ {
		g.expandNode(pairBuf[:2*g.sec], nodes[idx], treeIdx, idx)
		nodes[2*idx] = append([]byte(nil), pairBuf[:g.sec]...)
		nodes[2*idx+1] = append([]byte(nil), pairBuf[g.sec:2*g.sec]...)
	}
	coms := make([][]byte, nLeaves)
	for leaf := range nLeaves {
		coms[leaf] = g.commitLeaf(nodes[nLeaves+leaf], treeIdx, leaf)
	}
	return ggmTree{depth: depth, nodes: nodes, coms: coms}
}

func (g ggmCtx) expandNode(dst, node []byte, treeIdx, nodeIdx int) {
	var meta [8]byte
	binary.BigEndian.PutUint32(meta[0:4], uint32(treeIdx)) //nolint:gosec // small tree index
	binary.BigEndian.PutUint32(meta[4:8], uint32(nodeIdx)) //nolint:gosec // small node index
	xof := sha3.NewSHAKE256()
	_, _ = xof.Write([]byte(domGGMPRG))
	_, _ = xof.Write(g.iv)
	_, _ = xof.Write(meta[:])
	_, _ = xof.Write(node)
	_, _ = xof.Read(dst)
}

func (g ggmCtx) commitLeaf(seed []byte, treeIdx, leafIdx int) []byte {
	var meta [8]byte
	binary.BigEndian.PutUint32(meta[0:4], uint32(treeIdx)) //nolint:gosec // small tree index
	binary.BigEndian.PutUint32(meta[4:8], uint32(leafIdx)) //nolint:gosec // small leaf index
	out := make([]byte, g.comLen)
	xof := sha3.NewSHAKE256()
	_, _ = xof.Write([]byte(domGGMCom))
	_, _ = xof.Write(g.iv)
	_, _ = xof.Write(meta[:])
	_, _ = xof.Write(seed)
	_, _ = xof.Read(out)
	return out
}

func (g ggmCtx) expandLeafBits(dst, seed []byte, treeIdx, leafIdx int) {
	var meta [8]byte
	binary.BigEndian.PutUint32(meta[0:4], uint32(treeIdx)) //nolint:gosec // small tree index
	binary.BigEndian.PutUint32(meta[4:8], uint32(leafIdx)) //nolint:gosec // small leaf index
	xof := sha3.NewSHAKE256()
	_, _ = xof.Write([]byte(domLeaf))
	_, _ = xof.Write(g.iv)
	_, _ = xof.Write(meta[:])
	_, _ = xof.Write(seed)
	_, _ = xof.Read(dst)
}

func xorSlice(dst, src []byte) {
	for i := range dst {
		dst[i] ^= src[i]
	}
}

func (g ggmCtx) treeVoleProver(cfg Config, tIdx int, tr ggmTree) (u []byte, vCols [][]byte) {
	voleB := cfg.totalVoleBytes()
	u = make([]byte, voleB)
	vCols = make([][]byte, tr.depth)
	for b := range tr.depth {
		vCols[b] = make([]byte, voleB)
	}
	nLeaves := 1 << tr.depth
	leafBuf := make([]byte, voleB)
	defer clearBytes(leafBuf)
	for leaf := range nLeaves {
		g.expandLeafBits(leafBuf, tr.nodes[nLeaves+leaf], tIdx, leaf)
		xorSlice(u, leafBuf)
		for b := range tr.depth {
			if (leaf>>b)&1 == 1 {
				xorSlice(vCols[b], leafBuf)
			}
		}
	}
	return u, vCols
}

func transposeVoleCols(cols [][]byte, totalBits int) []Elem {
	out := make([]Elem, totalBits)
	for colIdx, col := range cols {
		word := colIdx / 64
		bitMask := uint64(1) << (colIdx & 63)
		for bit := range totalBits {
			if (col[bit/8]>>(bit&7))&1 == 1 {
				out[bit][word] |= bitMask
			}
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
	mu    []byte
	hCom  []byte
	corrs [][]byte
	dCorr []byte
	iv    []byte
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

type chall2In struct {
	chall1Seed []byte
	dCorr      []byte
	a1Bytes    []byte
	a0Bytes    []byte
}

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

func extractTreeDelta(deltaBytes []byte, bitOff, depth int) int {
	val := 0
	for b := range depth {
		pos := bitOff + b
		if (deltaBytes[pos/8]>>(pos&7))&1 == 1 {
			val |= 1 << b
		}
	}
	return val
}

func openGGMPath(tr ggmTree, hiddenLeaf int, dst []byte) []byte {
	nLeaves := 1 << tr.depth
	cur := nLeaves + hiddenLeaf
	for range tr.depth {
		sib := cur ^ 1
		dst = append(dst, tr.nodes[sib]...)
		cur >>= 1
	}
	return dst
}

type treeOpen struct {
	tIdx      int
	depth     int
	hidden    int
	pathBytes []byte
	hiddenCom []byte
}

func (g ggmCtx) reconstructTreeAndVole(cfg Config, op treeOpen) (coms [][]byte, qCols [][]byte) {
	nLeaves := 1 << op.depth
	nodes := make([][]byte, 2*nLeaves)
	cur := nLeaves + op.hidden
	for level := range op.depth {
		sib := cur ^ 1
		nodes[sib] = op.pathBytes[level*g.sec : (level+1)*g.sec]
		cur >>= 1
	}
	var pairBuf [64]byte
	defer clearBytes(pairBuf[:])
	for idx := 1; idx < nLeaves; idx++ {
		if nodes[idx] == nil {
			continue
		}
		g.expandNode(pairBuf[:2*g.sec], nodes[idx], op.tIdx, idx)
		nodes[2*idx] = append([]byte(nil), pairBuf[:g.sec]...)
		nodes[2*idx+1] = append([]byte(nil), pairBuf[g.sec:2*g.sec]...)
	}
	coms = make([][]byte, nLeaves)
	voleB := cfg.totalVoleBytes()
	qCols = make([][]byte, op.depth)
	for b := range op.depth {
		qCols[b] = make([]byte, voleB)
	}
	leafBuf := make([]byte, voleB)
	for leaf := range nLeaves {
		if leaf == op.hidden {
			coms[leaf] = op.hiddenCom
			continue
		}
		coms[leaf] = g.commitLeaf(nodes[nLeaves+leaf], op.tIdx, leaf)
		g.expandLeafBits(leafBuf, nodes[nLeaves+leaf], op.tIdx, leaf)
		xorLeafIntoCols(qCols, leafBuf, leaf^op.hidden)
	}
	return coms, qCols
}

func xorLeafIntoCols(qCols [][]byte, leafBuf []byte, diff int) {
	for b := range qCols {
		if (diff>>b)&1 == 1 {
			xorSlice(qCols[b], leafBuf)
		}
	}
}

// Prove executes VOLEitH commitment + QuickSilver constraint evaluation via evalFn
// and returns the serialized non-interactive ZK proof.
func Prove(cfg Config, in ProveInput, evalFn func(*ProverState)) []byte {
	sec := cfg.secBytes()
	iv, trees, u0, corrs, vCols := setupProverTrees(cfg, in.Rho)
	hCom := computeHCom(sec, iv, trees)

	// Commit witness correction dCorr = witness ^ u0 BEFORE deriving QuickSilver batching challenges.
	dCorr := make([]byte, cfg.witnessBytes())
	for i := range dCorr {
		dCorr[i] = in.Witness[i] ^ u0[i]
	}

	chall1 := computeChall1(chall1In{mu: in.Mu, hCom: hCom, corrs: corrs, dCorr: dCorr, iv: iv})
	var chall1Seed [32]byte
	_, _ = chall1.Read(chall1Seed[:sec])

	vAll := transposeVoleCols(vCols, cfg.totalVoleBits())
	maskU := extractMaskU(cfg, u0)
	maskV := cfg.Field.LiftPowerBasis(vAll[cfg.WitnessBits:])

	ps := &ProverState{
		Field:  cfg.Field,
		W:      in.Witness,
		VTags:  vAll[:cfg.WitnessBits],
		MaskU:  maskU,
		MaskV:  maskV,
		chiXOF: chall1,
	}
	evalFn(ps)

	a1Tilde := cfg.Field.Add(ps.A1, ps.MaskU)
	a0Tilde := cfg.Field.Add(ps.A0, ps.MaskV)
	var a1Buf, a0Buf [32]byte
	cfg.Field.PutBytes(a1Buf[:sec], a1Tilde)
	cfg.Field.PutBytes(a0Buf[:sec], a0Tilde)
	chall2 := computeChall2(sec, chall2In{
		chall1Seed: chall1Seed[:sec],
		dCorr:      dCorr,
		a1Bytes:    a1Buf[:sec],
		a0Bytes:    a0Buf[:sec],
	})

	proof := packProof(cfg, proofParts{
		iv:      iv,
		dCorr:   dCorr,
		corrs:   corrs,
		a1Bytes: a1Buf[:sec],
		chall2:  chall2,
		trees:   trees,
	})
	clearElems(vAll)
	wipeProverState(ps)
	clearBytes(chall1Seed[:])
	clearBytes(a1Buf[:])
	clearBytes(a0Buf[:])
	wipeProverTemps(u0, corrs, vCols, trees)
	return proof
}

//go:noinline
func wipeProverState(ps *ProverState) {
	ps.MaskU = Elem{}
	ps.MaskV = Elem{}
	ps.A1 = Elem{}
	ps.A0 = Elem{}
	runtime.KeepAlive(ps)
}

func setupProverTrees(cfg Config, rho []byte) (iv []byte, trees []ggmTree, u0 []byte, corrs, vCols [][]byte) {
	sec := cfg.secBytes()
	xof := sha3.NewSHAKE256()
	_, _ = xof.Write(rho)
	iv = make([]byte, sec)
	_, _ = xof.Read(iv)
	g := ggmCtx{sec: sec, comLen: cfg.comBytes(), iv: iv}

	trees = make([]ggmTree, len(cfg.Depths))
	corrs = make([][]byte, 0, len(cfg.Depths)-1)
	vCols = make([][]byte, 0, cfg.Field.Bits())
	rootBuf := make([]byte, sec)
	defer clearBytes(rootBuf)

	for tIdx, dU8 := range cfg.Depths {
		d := int(dU8)
		_, _ = xof.Read(rootBuf)
		tr := g.buildTree(tIdx, d, rootBuf)
		trees[tIdx] = tr
		uT, cols := g.treeVoleProver(cfg, tIdx, tr)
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

func extractMaskU(cfg Config, u0 []byte) Elem {
	maskBytes := u0[cfg.witnessBytes():]
	return cfg.Field.FromBytes(maskBytes)
}

type proofParts struct {
	iv      []byte
	dCorr   []byte
	corrs   [][]byte
	a1Bytes []byte
	chall2  []byte
	trees   []ggmTree
}

func packProof(cfg Config, p proofParts) []byte {
	out := make([]byte, 0, cfg.ProofSize())
	out = append(out, p.iv...)
	out = append(out, p.dCorr...)
	for _, c := range p.corrs {
		out = append(out, c...)
	}
	out = append(out, p.a1Bytes...)
	out = append(out, p.chall2...)
	bitOff := 0
	for _, tr := range p.trees {
		hidden := extractTreeDelta(p.chall2, bitOff, tr.depth)
		bitOff += tr.depth
		out = append(out, tr.coms[hidden]...)
		out = openGGMPath(tr, hidden, out)
	}
	return out
}

func wipeProverTemps(u0 []byte, corrs, vCols [][]byte, trees []ggmTree) {
	clearBytes(u0)
	for _, c := range corrs {
		clearBytes(c)
	}
	for _, vc := range vCols {
		clearBytes(vc)
	}
	for _, tr := range trees {
		for _, n := range tr.nodes {
			clearBytes(n)
		}
	}
}

// Verify checks a serialized VOLEitH + QuickSilver proof against mu using evalFn.
func Verify(cfg Config, mu, proof []byte, evalFn func(*VerifierState)) bool {
	if len(proof) != cfg.ProofSize() {
		return false
	}
	sec := cfg.secBytes()
	voleB := cfg.totalVoleBytes()
	off := 0
	iv := proof[off : off+sec]
	off += sec
	dCorr := proof[off : off+cfg.witnessBytes()]
	off += cfg.witnessBytes()

	corrs := make([][]byte, len(cfg.Depths)-1)
	for i := range corrs {
		corrs[i] = proof[off : off+voleB]
		off += voleB
	}
	a1Bytes := proof[off : off+sec]
	off += sec
	chall2 := proof[off : off+sec]
	off += sec

	hCom, qCols := reconstructAllTrees(cfg, verifyTreesIn{
		iv:       iv,
		chall2:   chall2,
		corrs:    corrs,
		openData: proof[off:],
	})
	applyWitnessCorrection(qCols, chall2, dCorr)

	chall1 := computeChall1(chall1In{mu: mu, hCom: hCom, corrs: corrs, dCorr: dCorr, iv: iv})
	var chall1Seed [32]byte
	_, _ = chall1.Read(chall1Seed[:sec])

	qAll := transposeVoleCols(qCols, cfg.totalVoleBits())
	delta := cfg.Field.FromBytes(chall2)
	vs := &VerifierState{
		Field:  cfg.Field,
		Delta:  delta,
		QTags:  qAll[:cfg.WitnessBits],
		MaskQ:  cfg.Field.LiftPowerBasis(qAll[cfg.WitnessBits:]),
		chiXOF: chall1,
	}
	evalFn(vs)

	a1Tilde := cfg.Field.FromBytes(a1Bytes)
	qTotal := cfg.Field.Add(vs.QAcc, vs.MaskQ)
	a0Tilde := cfg.Field.Add(qTotal, cfg.Field.Mul(a1Tilde, delta))
	var a0Buf [32]byte
	cfg.Field.PutBytes(a0Buf[:sec], a0Tilde)
	wantChall2 := computeChall2(sec, chall2In{
		chall1Seed: chall1Seed[:sec],
		dCorr:      dCorr,
		a1Bytes:    a1Bytes,
		a0Bytes:    a0Buf[:sec],
	})
	return subtle.ConstantTimeCompare(chall2, wantChall2) == 1
}

type verifyTreesIn struct {
	iv       []byte
	chall2   []byte
	corrs    [][]byte
	openData []byte
}

func reconstructAllTrees(cfg Config, in verifyTreesIn) ([]byte, [][]byte) {
	g := ggmCtx{sec: cfg.secBytes(), comLen: cfg.comBytes(), iv: in.iv}
	hComXOF := sha3.NewSHAKE256()
	_, _ = hComXOF.Write([]byte(domHCom))
	_, _ = hComXOF.Write(in.iv)

	qCols := make([][]byte, 0, cfg.Field.Bits())
	bitOff := 0
	off := 0
	for tIdx, dU8 := range cfg.Depths {
		d := int(dU8)
		hidden := extractTreeDelta(in.chall2, bitOff, d)
		hiddenCom := in.openData[off : off+g.comLen]
		off += g.comLen
		pathLen := d * g.sec
		pathBytes := in.openData[off : off+pathLen]
		off += pathLen

		coms, cols := g.reconstructTreeAndVole(cfg, treeOpen{
			tIdx: tIdx, depth: d, hidden: hidden,
			pathBytes: pathBytes, hiddenCom: hiddenCom,
		})
		for _, c := range coms {
			_, _ = hComXOF.Write(c)
		}
		if tIdx > 0 {
			applyTreeCorr(cols, in.corrs[tIdx-1], hidden)
		}
		qCols = append(qCols, cols...)
		bitOff += d
	}
	hCom := make([]byte, 2*g.sec)
	_, _ = hComXOF.Read(hCom)
	return hCom, qCols
}

func applyTreeCorr(cols [][]byte, corr []byte, hidden int) {
	for b := range cols {
		if (hidden>>b)&1 == 1 {
			xorSlice(cols[b], corr)
		}
	}
}

func applyWitnessCorrection(qCols [][]byte, chall2, dCorr []byte) {
	for bitPos, col := range qCols {
		if (chall2[bitPos/8]>>(bitPos&7))&1 == 1 {
			for i := range dCorr {
				col[i] ^= dCorr[i]
			}
		}
	}
}

//go:noinline
func clearBytes(b []byte) {
	clear(b)
	runtime.KeepAlive(b)
}

//go:noinline
func clearElems(e []Elem) {
	clear(e)
	runtime.KeepAlive(e)
}
