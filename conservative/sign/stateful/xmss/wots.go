package xmss

import (
	"crypto/sha256"
	"encoding/binary"

	"gosuda.org/pqc/conservative/internal/keccak"
	"gosuda.org/pqc/conservative/internal/subtleext"
)

const (
	adrsTypeOTS   uint32 = 0
	adrsTypeLTree uint32 = 1
	adrsTypeHash  uint32 = 2
)

type adrs [8]uint32

func (a *adrs) setLayer(v uint32)      { a[0] = v }
func (a *adrs) setTree(v uint64)       { a[1] = uint32(v >> 32); a[2] = uint32(v & 0xFFFFFFFF) }
func (a *adrs) setType(t uint32)       { a[3] = t; a[4] = 0; a[5] = 0; a[6] = 0; a[7] = 0 }
func (a *adrs) setOTS(v uint32)        { a[4] = v }
func (a *adrs) setChain(v uint32)      { a[5] = v }
func (a *adrs) setHash(v uint32)       { a[6] = v }
func (a *adrs) setLTree(v uint32)      { a[4] = v }
func (a *adrs) setTreeHeight(v uint32) { a[5] = v }
func (a *adrs) setTreeIndex(v uint32)  { a[6] = v }
func (a *adrs) setKeyAndMask(v uint32) { a[7] = v }

func (a *adrs) bytes(dst *[32]byte) {
	for i := range 8 {
		binary.BigEndian.PutUint32(dst[i*4:i*4+4], a[i])
	}
}

type xmssCtx struct {
	p       Parameters
	skSeed  *[32]byte
	pubSeed *[32]byte
}

type treeCoord struct {
	layer   uint32
	tree    uint64
	leafIdx uint32
}

func xmssHash(p Parameters, out *[32]byte, domByte byte, parts ...[]byte) {
	var dom [32]byte
	dom[31] = domByte
	if p.useSHAKE {
		var s keccak.Sponge
		if p.shake256 {
			s = keccak.NewSHAKE256()
		} else {
			s = keccak.NewSHAKE128()
		}
		s.Write(dom[:])
		for _, pt := range parts {
			s.Write(pt)
		}
		s.Read(out[:])
		s.Zeroize()
		return
	}
	h := sha256.New()
	_, _ = h.Write(dom[:])
	for _, pt := range parts {
		_, _ = h.Write(pt)
	}
	h.Sum(out[:0])
}

func (c xmssCtx) prf(out, key, m *[32]byte) {
	xmssHash(c.p, out, 3, key[:], m[:])
}

func (c xmssCtx) prfKeygen(out *[32]byte, a *adrs) {
	var ab [32]byte
	a.bytes(&ab)
	xmssHash(c.p, out, 4, c.skSeed[:], c.pubSeed[:], ab[:])
}

func (c xmssCtx) coreF(out, key, in *[32]byte) {
	xmssHash(c.p, out, 0, key[:], in[:])
}

func (c xmssCtx) coreH(out, key *[32]byte, pair [2]*[32]byte) {
	xmssHash(c.p, out, 1, key[:], pair[0][:], pair[1][:])
}

type msgHashReq struct {
	r    *[32]byte
	root *[32]byte
	idx  uint64
	msg  []byte
}

func hashMsgIn(p Parameters, out *[32]byte, req msgHashReq) {
	var idx32 [32]byte
	binary.BigEndian.PutUint64(idx32[24:32], req.idx)
	xmssHash(p, out, 2, req.r[:], req.root[:], idx32[:], req.msg)
}

func (c xmssCtx) randHash(out *[32]byte, pair [2]*[32]byte, a *adrs) {
	var ab, key, bm0, bm1, xLeft, xRight [32]byte
	a.setKeyAndMask(0)
	a.bytes(&ab)
	c.prf(&key, c.pubSeed, &ab)
	a.setKeyAndMask(1)
	a.bytes(&ab)
	c.prf(&bm0, c.pubSeed, &ab)
	a.setKeyAndMask(2)
	a.bytes(&ab)
	c.prf(&bm1, c.pubSeed, &ab)
	for i := range 32 {
		xLeft[i] = pair[0][i] ^ bm0[i]
		xRight[i] = pair[1][i] ^ bm1[i]
	}
	c.coreH(out, &key, [2]*[32]byte{&xLeft, &xRight})
}

type chainSpan struct {
	start uint8
	steps uint8
}

func (c xmssCtx) wotsChain(out, in *[32]byte, span chainSpan, a *adrs) {
	*out = *in
	start, steps := int(span.start), int(span.steps)
	endStep, ok := xmssWOTSChainSpanCore(start, steps)
	if !ok {
		return
	}
	var ab, key, bm, masked [32]byte
	for s := start; s < endStep; s++ {
		a.setHash(uint32(s & 0xFF))
		a.setKeyAndMask(0)
		a.bytes(&ab)
		c.prf(&key, c.pubSeed, &ab)
		a.setKeyAndMask(1)
		a.bytes(&ab)
		c.prf(&bm, c.pubSeed, &ab)
		for i := range 32 {
			masked[i] = out[i] ^ bm[i]
		}
		c.coreF(out, &key, &masked)
	}
	subtleext.Clear32(&key)
	subtleext.Clear32(&bm)
	subtleext.Clear32(&masked)
}

func baseW16(msg *[32]byte, lengths *[67]uint8) {
	xmssBaseW16Core(msg, lengths)
}

func (c xmssCtx) compressLTree(out *[32]byte, pk *[67][32]byte, a *adrs, leafIdx uint32) {
	a.setType(adrsTypeLTree)
	a.setLTree(leafIdx)
	lLen := xmssOTSLen
	height := uint32(0)
	for lLen <= len(pk) {
		pairs, hasOdd, nextLen, ok := xmssLTreeStepCore(lLen)
		if !ok || pairs < 0 || pairs > len(pk)/2 {
			break
		}
		a.setTreeHeight(height)
		for i := range pairs {
			a.setTreeIndex(uint32(i & 0xFFFF))
			c.randHash(&pk[i], [2]*[32]byte{&pk[2*i], &pk[2*i+1]}, a)
		}
		if hasOdd && lLen > 0 {
			pk[pairs] = pk[lLen-1]
		}
		lLen = nextLen
		height++
	}
	*out = pk[0]
}

func (c xmssCtx) wotsGenLeaf(out *[32]byte, loc treeCoord) {
	var a adrs
	a.setLayer(loc.layer)
	a.setTree(loc.tree)
	a.setType(adrsTypeOTS)
	a.setOTS(loc.leafIdx)

	var pk [67][32]byte
	var skElem [32]byte
	for i := range 67 {
		a.setChain(uint32(i))
		a.setHash(0)
		a.setKeyAndMask(0)
		c.prfKeygen(&skElem, &a)
		c.wotsChain(&pk[i], &skElem, chainSpan{start: 0, steps: 15}, &a)
	}
	subtleext.Clear32(&skElem)
	c.compressLTree(out, &pk, &a, loc.leafIdx)
}

func (c xmssCtx) hashSubtreeLevel(nodes [][32]byte, a *adrs, levelSize int) {
	n := len(nodes)
	for i := range levelSize {
		parent, c0, c1, ok := xmssSubtreeParentCore(levelSize, i, n)
		if !ok || parent < 0 || parent >= c0 || c0 >= c1 || c1 >= n {
			continue
		}
		a.setTreeIndex(uint32(i & 0x7FFFFFFF))
		c.randHash(&nodes[parent], [2]*[32]byte{&nodes[c0], &nodes[c1]}, a)
	}
}

func (c xmssCtx) buildSubtree(layer uint32, tree uint64) [][32]byte {
	leaves, totalNodes, ok := xmssSubtreeNodeCountCore(c.p.treeH)
	if !ok {
		return nil
	}
	nodes := make([][32]byte, totalNodes)
	for i := range leaves {
		if idx := leaves + i; idx >= 0 && idx < len(nodes) {
			c.wotsGenLeaf(&nodes[idx], treeCoord{layer: layer, tree: tree, leafIdx: uint32(i & 0x7FFFFFFF)})
		}
	}
	var a adrs
	a.setLayer(layer)
	a.setTree(tree)
	a.setType(adrsTypeHash)
	for h := range c.p.treeH {
		a.setTreeHeight(uint32(h & 0xFF))
		c.hashSubtreeLevel(nodes, &a, leaves>>uint8((h+1)&31))
	}
	return nodes
}

func (c xmssCtx) wotsSign(dst []byte, msg *[32]byte, loc treeCoord) {
	var lengths [67]uint8
	baseW16(msg, &lengths)

	var a adrs
	a.setLayer(loc.layer)
	a.setTree(loc.tree)
	a.setType(adrsTypeOTS)
	a.setOTS(loc.leafIdx)

	var skElem, sigElem [32]byte
	rem := dst
	for i := range 67 {
		if len(rem) < 32 {
			break
		}
		a.setChain(uint32(i))
		a.setHash(0)
		a.setKeyAndMask(0)
		c.prfKeygen(&skElem, &a)
		c.wotsChain(&sigElem, &skElem, chainSpan{start: 0, steps: lengths[i]}, &a)
		copy(rem[:32], sigElem[:])
		rem = rem[32:]
	}
	subtleext.Clear32(&skElem)
	subtleext.Clear32(&sigElem)
}

func (c xmssCtx) wotsPKFromSig(leafOut *[32]byte, sigBytes []byte, msg *[32]byte, loc treeCoord) {
	var lengths [67]uint8
	baseW16(msg, &lengths)

	var a adrs
	a.setLayer(loc.layer)
	a.setTree(loc.tree)
	a.setType(adrsTypeOTS)
	a.setOTS(loc.leafIdx)

	var pk [67][32]byte
	var elem [32]byte
	rem := sigBytes
	for i := range 67 {
		if len(rem) < 32 {
			break
		}
		start, steps, ok := xmssWOTSVerifySpanCore(lengths[i])
		if !ok {
			break
		}
		a.setChain(uint32(i))
		copy(elem[:], rem[:32])
		rem = rem[32:]
		c.wotsChain(&pk[i], &elem, chainSpan{start: start, steps: steps}, &a)
	}
	c.compressLTree(leafOut, &pk, &a, loc.leafIdx)
}

func (c xmssCtx) computeRootFromAuth(rootOut, leaf *[32]byte, authBytes []byte, loc treeCoord) {
	cur := *leaf
	var a adrs
	a.setLayer(loc.layer)
	a.setTree(loc.tree)
	a.setType(adrsTypeHash)
	idx := loc.leafIdx
	var sib [32]byte
	rem := authBytes
	for h := range c.p.treeH {
		if len(rem) < 32 {
			break
		}
		a.setTreeHeight(uint32(h & 0xFF))
		a.setTreeIndex(idx >> 1)
		copy(sib[:], rem[:32])
		rem = rem[32:]
		if idx&1 == 1 {
			c.randHash(&cur, [2]*[32]byte{&sib, &cur}, &a)
		} else {
			c.randHash(&cur, [2]*[32]byte{&cur, &sib}, &a)
		}
		idx >>= 1
	}
	*rootOut = cur
}
