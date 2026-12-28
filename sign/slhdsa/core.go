package slhdsa

import (
	"crypto/subtle"

	"gosuda.org/pqc/internal/subtleext"
)

func (s paramSpec) valid() bool {
	return validSLHParamSpec(s)
}

func (c *slhCtx) validSpec() bool {
	return c.spec.valid()
}

func getKeyPair(a *adrs) uint32 {
	return adrsGetKeyPairBytes((*[adrsSize]byte)(a))
}

func (c *slhCtx) xmssNode(dst []byte, idx, z uint32, baseAdrs *adrs) {
	n := c.spec.n
	if n <= 0 || n > maxN || len(dst) < n {
		return
	}
	if z == 0 {
		leafAdrs := *baseAdrs
		leafAdrs.setTypeAndClear(adrsWOTSHash)
		leafAdrs.setKeyPair(idx)
		c.wotsPKGen(dst[:n], &leafAdrs)
		return
	}
	var left, right [maxN]byte
	c.xmssNode(left[:n], 2*idx, z-1, baseAdrs)
	c.xmssNode(right[:n], 2*idx+1, z-1, baseAdrs)
	tAdrs := *baseAdrs
	tAdrs.setTypeAndClear(adrsTree)
	tAdrs.setTreeHeight(z)
	tAdrs.setTreeIndex(idx)
	c.hashH(dst[:n], left[:n], right[:n], &tAdrs)
}

func (c *slhCtx) xmssSign(sigOut, msg []byte, idx uint32, baseAdrs *adrs) {
	if !c.validSpec() {
		return
	}
	n, hp := c.spec.n, c.spec.hp
	authOff := c.spec.wotsLen() * n
	wAdrs := *baseAdrs
	wAdrs.setTypeAndClear(adrsWOTSHash)
	wAdrs.setKeyPair(idx)
	c.wotsSign(sliceRange(sigOut, 0, authOff), msg, &wAdrs)

	for j := range hp {
		sib := (idx >> uint(j)) ^ 1
		lo, hi, ok := xmssAuthSliceBounds(c.spec, j)
		if !ok {
			return
		}
		c.xmssNode(sliceRange(sigOut, lo, hi), sib, uint32(j), baseAdrs)
	}
}

type xmssSigInput struct {
	idx uint32
	sig []byte
	msg []byte
}

func (c *slhCtx) xmssPKFromSig(dst []byte, in xmssSigInput, baseAdrs *adrs) {
	n, hp := c.spec.n, c.spec.hp
	if !c.validSpec() || n <= 0 || n > maxN || len(dst) < n {
		return
	}
	authOff := c.spec.wotsLen() * n
	wAdrs := *baseAdrs
	wAdrs.setTypeAndClear(adrsWOTSHash)
	wAdrs.setKeyPair(in.idx)
	var node [maxN]byte
	c.wotsPKFromSig(node[:n], sliceRange(in.sig, 0, authOff), in.msg, &wAdrs)

	tAdrs := *baseAdrs
	tAdrs.setTypeAndClear(adrsTree)
	curIdx := in.idx
	for k := range hp {
		lo, hi, ok := xmssAuthSliceBounds(c.spec, k)
		if !ok {
			return
		}
		auth := sliceRange(in.sig, lo, hi)
		tAdrs.setTreeHeight(uint32(k + 1))
		tAdrs.setTreeIndex(curIdx >> 1)
		if (curIdx & 1) == 0 {
			c.hashH(node[:n], node[:n], auth, &tAdrs)
		} else {
			c.hashH(node[:n], auth, node[:n], &tAdrs)
		}
		curIdx >>= 1
	}
	copy(dst[:n], node[:n])
}

func (c *slhCtx) htSign(sigOut, msg []byte, idxTree uint64, idxLeaf uint32) {
	n, hp, d := c.spec.n, c.spec.hp, c.spec.d
	lo0, hi0, ok0 := htLayerSliceBounds(c.spec, 0)
	if !ok0 || n <= 0 || n > maxN {
		return
	}
	var a adrs
	a.setLayer(0)
	a.setTree(idxTree)
	firstLayer := sliceRange(sigOut, lo0, hi0)
	c.xmssSign(firstLayer, msg, idxLeaf, &a)

	var root [maxN]byte
	c.xmssPKFromSig(root[:n], xmssSigInput{idx: idxLeaf, sig: firstLayer, msg: msg}, &a)

	leafMask := uint64((1 << uint(hp)) - 1)
	for j := 1; j < d; j++ {
		idxLeaf = uint32(idxTree & leafMask) //nolint:gosec // masked by hp <= 9 bits
		idxTree >>= uint(hp)
		a.setLayer(uint32(j))
		a.setTree(idxTree)
		lo, hi, ok := htLayerSliceBounds(c.spec, j)
		if !ok {
			return
		}
		layer := sliceRange(sigOut, lo, hi)
		c.xmssSign(layer, root[:n], idxLeaf, &a)
		if j < d-1 {
			c.xmssPKFromSig(root[:n], xmssSigInput{idx: idxLeaf, sig: layer, msg: root[:n]}, &a)
		}
	}
}

func (c *slhCtx) htVerify(msg, sigHT []byte, idxTree uint64, idxLeaf uint32) bool {
	n, hp, d := c.spec.n, c.spec.hp, c.spec.d
	lo0, hi0, ok0 := htLayerSliceBounds(c.spec, 0)
	if !ok0 || n <= 0 || n > maxN {
		return false
	}
	var a adrs
	a.setLayer(0)
	a.setTree(idxTree)
	var node [maxN]byte
	c.xmssPKFromSig(node[:n], xmssSigInput{idx: idxLeaf, sig: sliceRange(sigHT, lo0, hi0), msg: msg}, &a)

	leafMask := uint64((1 << uint(hp)) - 1)
	for j := 1; j < d; j++ {
		idxLeaf = uint32(idxTree & leafMask) //nolint:gosec // masked by hp <= 9 bits
		idxTree >>= uint(hp)
		a.setLayer(uint32(j))
		a.setTree(idxTree)
		lo, hi, ok := htLayerSliceBounds(c.spec, j)
		if !ok {
			return false
		}
		layer := sliceRange(sigHT, lo, hi)
		c.xmssPKFromSig(node[:n], xmssSigInput{idx: idxLeaf, sig: layer, msg: node[:n]}, &a)
	}
	return subtle.ConstantTimeCompare(node[:n], c.pkRoot[:n]) == 1
}

func base2b(out []uint32, x []byte, b, count int) {
	if b <= 0 || b > 24 || count < 0 || count > len(out) {
		return
	}
	inIdx := 0
	bits := 0
	var total uint32
	mask := uint32((1 << uint(b)) - 1)
	for i := range count {
		for bits < b {
			if inIdx < 0 || inIdx >= len(x) {
				return
			}
			total = (total << 8) | uint32(x[inIdx])
			inIdx++
			bits += 8
		}
		bits -= b
		out[i] = (total >> uint(bits)) & mask
	}
}

func (c *slhCtx) forsSKGen(dst []byte, baseAdrs *adrs, idx uint32) {
	n := c.spec.n
	if n <= 0 || n > maxN || len(dst) < n {
		return
	}
	skAdrs := *baseAdrs
	skAdrs.setTypeAndClear(adrsFORSPRF)
	skAdrs.setKeyPair(getKeyPair(baseAdrs))
	skAdrs.setTreeIndex(idx)
	c.prf(dst[:n], &skAdrs)
}

func (c *slhCtx) forsNode(dst []byte, idx, z uint32, baseAdrs *adrs) {
	n := c.spec.n
	if n <= 0 || n > maxN || len(dst) < n {
		return
	}
	if z == 0 {
		var sk [maxN]byte
		c.forsSKGen(sk[:n], baseAdrs, idx)
		fAdrs := *baseAdrs
		fAdrs.setTreeHeight(0)
		fAdrs.setTreeIndex(idx)
		c.hashF(dst[:n], sk[:n], &fAdrs)
		subtleext.ClearBytes(sk[:])
		return
	}
	if z == 2 && c.spec.isSHAKE {
		c.forsNodeHeight2SHAKE(dst[:n], idx, baseAdrs)
		return
	}
	var left, right [maxN]byte
	c.forsNode(left[:n], 2*idx, z-1, baseAdrs)
	c.forsNode(right[:n], 2*idx+1, z-1, baseAdrs)
	fAdrs := *baseAdrs
	fAdrs.setTreeHeight(z)
	fAdrs.setTreeIndex(idx)
	c.hashH(dst[:n], left[:n], right[:n], &fAdrs)
}

func (c *slhCtx) forsNodeHeight2SHAKE(dst []byte, idx uint32, baseAdrs *adrs) {
	n := c.spec.n
	if n <= 0 || n > maxN || len(dst) < n {
		return
	}
	kp := getKeyPair(baseAdrs)
	var skA, fA [4]adrs
	var skBuf, leafBuf [4][maxN]byte
	for lane := range uint32(4) {
		leafIdx := 4*idx + lane
		skA[lane] = *baseAdrs
		skA[lane].setTypeAndClear(adrsFORSPRF)
		skA[lane].setKeyPair(kp)
		skA[lane].setTreeIndex(leafIdx)
		fA[lane] = *baseAdrs
		fA[lane].setTreeHeight(0)
		fA[lane].setTreeIndex(leafIdx)
	}
	skSlices := [4][]byte{skBuf[0][:n], skBuf[1][:n], skBuf[2][:n], skBuf[3][:n]}
	leafSlices := [4][]byte{leafBuf[0][:n], leafBuf[1][:n], leafBuf[2][:n], leafBuf[3][:n]}
	c.prf4x(skSlices, [4]*adrs{&skA[0], &skA[1], &skA[2], &skA[3]})
	c.hashF4x(leafSlices, skSlices, [4]*adrs{&fA[0], &fA[1], &fA[2], &fA[3]})
	clearBuf4(&skBuf)

	var left, right [maxN]byte
	hAdrs := *baseAdrs
	hAdrs.setTreeHeight(1)
	hAdrs.setTreeIndex(2 * idx)
	c.hashH(left[:n], leafBuf[0][:n], leafBuf[1][:n], &hAdrs)
	hAdrs.setTreeIndex(2*idx + 1)
	c.hashH(right[:n], leafBuf[2][:n], leafBuf[3][:n], &hAdrs)
	hAdrs.setTreeHeight(2)
	hAdrs.setTreeIndex(idx)
	c.hashH(dst[:n], left[:n], right[:n], &hAdrs)
}

func (c *slhCtx) forsSign(sigOut, md []byte, baseAdrs *adrs) {
	n, k, a := c.spec.n, c.spec.k, c.spec.a
	if !c.validSpec() || k <= 0 || k > 35 {
		return
	}
	var indices [35]uint32
	base2b(indices[:k], md, a, k)

	for i := range k {
		base, _, okTree := forsTreeSliceBounds(c.spec, i)
		if !okTree {
			return
		}
		treeOff := uint32(i) << uint(a)
		c.forsSKGen(sliceRange(sigOut, base, base+n), baseAdrs, treeOff+indices[i])
		for j := range a {
			sib := (indices[i] >> uint(j)) ^ 1
			lo, hi, okAuth := forsAuthPathBounds(c.spec, base, j)
			if !okAuth {
				return
			}
			c.forsNode(sliceRange(sigOut, lo, hi), (uint32(i)<<uint(a-j))+sib, uint32(j), baseAdrs)
		}
	}
}

type forsLeaf struct {
	treeNum uint32
	idx     uint32
	sigTree []byte
}

func (c *slhCtx) forsTreeRoot(node []byte, leaf forsLeaf, baseAdrs *adrs) {
	n, a := c.spec.n, c.spec.a
	treeIdx := (leaf.treeNum << uint(a)) + leaf.idx
	fAdrs := *baseAdrs
	fAdrs.setTreeHeight(0)
	fAdrs.setTreeIndex(treeIdx)
	c.hashF(node, sliceRange(leaf.sigTree, 0, n), &fAdrs)
	for j := range a {
		lo, hi, ok := forsAuthPathBounds(c.spec, 0, j)
		if !ok {
			return
		}
		auth := sliceRange(leaf.sigTree, lo, hi)
		fAdrs.setTreeHeight(uint32(j + 1))
		isRight := (leaf.idx >> uint(j)) & 1
		treeIdx >>= 1
		fAdrs.setTreeIndex(treeIdx)
		if isRight == 0 {
			c.hashH(node, node, auth, &fAdrs)
		} else {
			c.hashH(node, auth, node, &fAdrs)
		}
	}
}

func (c *slhCtx) forsPKFromSig(dst, sigFORS, md []byte, baseAdrs *adrs) {
	n, k, a := c.spec.n, c.spec.k, c.spec.a
	if !c.validSpec() || n <= 0 || n > maxN || k <= 0 || k > 35 || len(dst) < n {
		return
	}
	var indices [35]uint32
	base2b(indices[:k], md, a, k)

	var roots [35 * maxN]byte
	var node [maxN]byte
	for i := range k {
		lo, hi, ok := forsTreeSliceBounds(c.spec, i)
		if !ok {
			return
		}
		sigTree := sliceRange(sigFORS, lo, hi)
		c.forsTreeRoot(node[:n], forsLeaf{treeNum: uint32(i), idx: indices[i], sigTree: sigTree}, baseAdrs)
		copy(sliceRange(roots[:], i*n, (i+1)*n), node[:n])
	}
	rAdrs := *baseAdrs
	rAdrs.setTypeAndClear(adrsFORSRoots)
	rAdrs.setKeyPair(getKeyPair(baseAdrs))
	c.hashT(dst[:n], sliceRange(roots[:], 0, k*n), &rAdrs)
}

func readBEUint64(b []byte) uint64 {
	var v uint64
	for _, x := range b {
		v = (v << 8) | uint64(x)
	}
	return v
}

func splitDigest(spec paramSpec, digest []byte) (md []byte, idxTree uint64, idxLeaf uint32) {
	lay, ok := computeSLHDigestLayout(spec)
	if !ok {
		return nil, 0, 0
	}
	kaBytes := int(lay.kaBytes)
	treeBits := int(lay.treeBits)
	treeBytes := int(lay.treeBytes)
	leafBits := int(lay.leafBits)
	leafBytes := int(lay.leafBytes)

	md = sliceRange(digest, 0, kaBytes)
	idxTree = readBEUint64(sliceRange(digest, kaBytes, kaBytes+treeBytes))
	if treeBits > 0 && treeBits < 64 {
		idxTree &= (uint64(1) << uint(treeBits)) - 1
	}
	idxLeaf = uint32(readBEUint64(sliceRange(digest, kaBytes+treeBytes, kaBytes+treeBytes+leafBytes))) //nolint:gosec // masked below
	if leafBits > 0 && leafBits < 32 {
		idxLeaf &= (uint32(1) << uint(leafBits)) - 1
	}
	return md, idxTree, idxLeaf
}

func keyGenInternal(spec paramSpec, seed, skOut, pkOut []byte) {
	n := spec.n
	if !spec.valid() || n <= 0 || n > maxN {
		return
	}
	var ctx slhCtx
	ctx.spec = spec
	copy(ctx.skSeed[:n], sliceRange(seed, 0, n))
	copy(ctx.pkSeed[:n], sliceRange(seed, 2*n, 3*n))

	var a adrs
	a.setLayer(uint32(spec.d - 1))                       //nolint:gosec // d in [7, 22]
	ctx.xmssNode(ctx.pkRoot[:n], 0, uint32(spec.hp), &a) //nolint:gosec // hp in [3, 9]

	copy(sliceRange(skOut, 0, 3*n), sliceRange(seed, 0, 3*n))
	copy(sliceRange(skOut, 3*n, 4*n), ctx.pkRoot[:n])
	copy(sliceRange(pkOut, 0, n), ctx.pkSeed[:n])
	copy(sliceRange(pkOut, n, 2*n), ctx.pkRoot[:n])
	subtleext.ClearBytes(ctx.skSeed[:])
}

type slhSignArgs struct {
	sk      []byte
	optRand []byte
	mPrefix []byte
	msg     []byte
}

func signInternal(spec paramSpec, args slhSignArgs, sigOut []byte) {
	lay, ok := computeSLHSigLayout(spec)
	n, m := spec.n, spec.m
	if !ok || n <= 0 || n > maxN || m <= 0 || m > 64 {
		return
	}
	sk := args.sk
	var ctx slhCtx
	ctx.spec = spec
	copy(ctx.skSeed[:n], sliceRange(sk, 0, n))
	copy(ctx.pkSeed[:n], sliceRange(sk, 2*n, 3*n))
	copy(ctx.pkRoot[:n], sliceRange(sk, 3*n, 4*n))

	r := sliceRange(sigOut, int(lay.rOff), int(lay.forsOff))
	ctx.prfMsg(r, sliceRange(sk, n, 2*n), [3][]byte{args.optRand, args.mPrefix, args.msg})

	var digest [64]byte
	ctx.hMsg(digest[:m], r, args.mPrefix, args.msg)
	md, idxTree, idxLeaf := splitDigest(spec, digest[:m])

	var fAdrs adrs
	fAdrs.setTypeAndClear(adrsFORSTree)
	fAdrs.setTree(idxTree)
	fAdrs.setKeyPair(idxLeaf)

	sigFORS := sliceRange(sigOut, int(lay.forsOff), int(lay.htOff))
	ctx.forsSign(sigFORS, md, &fAdrs)

	var pkFORS [maxN]byte
	ctx.forsPKFromSig(pkFORS[:n], sigFORS, md, &fAdrs)
	ctx.htSign(sliceRange(sigOut, int(lay.htOff), len(sigOut)), pkFORS[:n], idxTree, idxLeaf)
	subtleext.ClearBytes(ctx.skSeed[:])
}

func verifyInternal(spec paramSpec, pk, sig []byte, msgParts [2][]byte) bool {
	lay, ok := computeSLHSigLayout(spec)
	n, m := spec.n, spec.m
	if !ok || n <= 0 || n > maxN || m <= 0 || m > 64 || len(pk) != 2*n || len(sig) != spec.sigSize {
		return false
	}
	var ctx slhCtx
	ctx.spec = spec
	copy(ctx.pkSeed[:n], sliceRange(pk, 0, n))
	copy(ctx.pkRoot[:n], sliceRange(pk, n, 2*n))

	r := sliceRange(sig, int(lay.rOff), int(lay.forsOff))
	var digest [64]byte
	ctx.hMsg(digest[:m], r, msgParts[0], msgParts[1])
	md, idxTree, idxLeaf := splitDigest(spec, digest[:m])

	var fAdrs adrs
	fAdrs.setTypeAndClear(adrsFORSTree)
	fAdrs.setTree(idxTree)
	fAdrs.setKeyPair(idxLeaf)

	var pkFORS [maxN]byte
	ctx.forsPKFromSig(pkFORS[:n], sliceRange(sig, int(lay.forsOff), int(lay.htOff)), md, &fAdrs)
	return ctx.htVerify(pkFORS[:n], sliceRange(sig, int(lay.htOff), len(sig)), idxTree, idxLeaf)
}
