package lms

import (
	"crypto/sha256"
	"crypto/subtle"
	"encoding/binary"

	"gosuda.org/pqc/conservative/internal/keccak"
	"gosuda.org/pqc/conservative/internal/subtleext"
)

const (
	dPBLC uint16 = 0x8080
	dMESG uint16 = 0x8181
	dLEAF uint16 = 0x8282
	dINTR uint16 = 0x8383

	idSize = 16
)

func hashSum(p Parameters, out []byte, parts ...[]byte) {
	m := p.m
	if m <= 0 || m > 32 || len(out) < m {
		return
	}
	if p.useSHAKE {
		xof := keccak.NewSHAKE256()
		for _, pt := range parts {
			xof.Write(pt)
		}
		xof.Read(out[:m])
		xof.Zeroize()
		return
	}
	h := sha256.New()
	for _, pt := range parts {
		_, _ = h.Write(pt)
	}
	var full [32]byte
	h.Sum(full[:0])
	copy(out[:m], full[:m])
	subtleext.Clear32(&full)
}

type otsCoord struct {
	q uint32
	i uint16
	j byte
}

type treeMat struct {
	id   []byte
	seed []byte
	tree []byte
}

func takeBytes(s []byte, n int) (head, tail []byte, ok bool) {
	if n < 0 || len(s) < n {
		return nil, nil, false
	}
	return s[:n], s[n:], true
}

func sliceRange(s []byte, lo, hi int) ([]byte, bool) {
	if lo < 0 || hi < lo || hi > len(s) {
		return nil, false
	}
	return s[lo:hi], true
}

func deriveOTSChainStart(p Parameters, out []byte, mat treeMat, c otsCoord) {
	m := p.m
	id, _, ok1 := takeBytes(mat.id, idSize)
	seed, _, ok2 := takeBytes(mat.seed, m)
	if m <= 0 || !ok1 || !ok2 {
		return
	}
	var qBuf [4]byte
	var iBuf [2]byte
	ff := [1]byte{0xFF}
	binary.BigEndian.PutUint32(qBuf[:], c.q)
	binary.BigEndian.PutUint16(iBuf[:], c.i)
	hashSum(p, out, id, qBuf[:], iBuf[:], ff[:], seed)
}

func otsChainStep(p Parameters, buf, id []byte, c otsCoord) {
	m := p.m
	if len(id) < idSize || m <= 0 || len(buf) < m {
		return
	}
	var qBuf [4]byte
	var iBuf [2]byte
	jBuf := [1]byte{c.j}
	binary.BigEndian.PutUint32(qBuf[:], c.q)
	binary.BigEndian.PutUint16(iBuf[:], c.i)
	hashSum(p, buf, id[:idSize], qBuf[:], iBuf[:], jBuf[:], buf[:m])
}

func computeOTSChainEnd(p Parameters, dst []byte, mat treeMat, c otsCoord) {
	maxSteps := (1 << uint8(p.w&15)) - 1
	deriveOTSChainStart(p, dst, mat, c)
	for j := range maxSteps {
		c.j = byte(j & 0xFF)
		otsChainStep(p, dst, mat.id, c)
	}
}

func otsPublicKey(p Parameters, out []byte, mat treeMat, q uint32) {
	m, pp := p.m, p.p
	total := pp * m
	var yAll [67 * 32]byte
	id, _, okID := takeBytes(mat.id, idSize)
	if !okID || m <= 0 || m > 32 || pp <= 0 || total <= 0 || total > len(yAll) {
		return
	}
	var qBuf [4]byte
	var dBuf [2]byte
	binary.BigEndian.PutUint32(qBuf[:], q)
	binary.BigEndian.PutUint16(dBuf[:], dPBLC)

	var tmp [32]byte
	yRem := yAll[:total]
	for i := range pp {
		computeOTSChainEnd(p, tmp[:m], mat, otsCoord{q: q, i: uint16(i & 0xFFFF)})
		if len(yRem) < m {
			break
		}
		copy(yRem[:m], tmp[:m])
		yRem = yRem[m:]
	}
	hashSum(p, out, id, qBuf[:], dBuf[:], yAll[:total])
	subtleext.Clear32(&tmp)
	subtleext.ClearBytes(yAll[:total])
}

func nodeSlice(nodes []byte, idx, m int) []byte {
	lo, hi, ok := lmsNodeSliceBoundsCore(len(nodes), idx, m)
	if !ok || lo < 0 || hi < lo || hi > len(nodes) {
		return nil
	}
	return nodes[lo:hi]
}

func fillMerkleLeaves(p Parameters, nodes []byte, mat treeMat, leaves int) bool {
	m := p.m
	id, _, okID := takeBytes(mat.id, idSize)
	if m <= 0 || m > 32 || !okID {
		return false
	}
	var dLeaf [2]byte
	binary.BigEndian.PutUint16(dLeaf[:], dLEAF)
	var rBuf [4]byte
	var otsPK [32]byte
	defer subtleext.Clear32(&otsPK)
	for q := range leaves {
		otsPublicKey(p, otsPK[:m], mat, uint32(q&0x7FFFFFFF))
		r := leaves + q
		dst := nodeSlice(nodes, r, m)
		if dst == nil {
			return false
		}
		binary.BigEndian.PutUint32(rBuf[:], uint32(r&0x7FFFFFFF))
		hashSum(p, dst, id, rBuf[:], dLeaf[:], otsPK[:m])
	}
	return true
}

func fillMerkleInternal(p Parameters, nodes, id []byte, leaves int) bool {
	m := p.m
	idHead, _, okID := takeBytes(id, idSize)
	if !okID {
		return false
	}
	var dIntr [2]byte
	binary.BigEndian.PutUint16(dIntr[:], dINTR)
	var rBuf [4]byte
	for r := leaves - 1; r >= 1; r-- {
		dst := nodeSlice(nodes, r, m)
		left := nodeSlice(nodes, 2*r, m)
		right := nodeSlice(nodes, 2*r+1, m)
		if dst == nil || left == nil || right == nil {
			return false
		}
		binary.BigEndian.PutUint32(rBuf[:], uint32(r&0x7FFFFFFF))
		hashSum(p, dst, idHead, rBuf[:], dIntr[:], left, right)
	}
	return true
}

func buildMerkleTree(p Parameters, id, seed []byte) ([]byte, bool) {
	m := p.m
	if m <= 0 || m > 32 || len(id) < idSize || len(seed) < m {
		return nil, false
	}
	leaves, totalBytes, ok := lmsTreeBufferBytesCore(p.h, m)
	if !ok {
		return nil, false
	}
	nodes := make([]byte, totalBytes)
	mat := treeMat{id: id, seed: seed}
	if !fillMerkleLeaves(p, nodes, mat, leaves) || !fillMerkleInternal(p, nodes, id, leaves) {
		subtleext.ClearBytes(nodes)
		return nil, false
	}
	return nodes, true
}

func writeAuthPath(p Parameters, rem, tree []byte, q uint32) bool {
	m, h := p.m, p.h
	leaves, _, ok := lmsTreeBufferBytesCore(h, m)
	if !ok || len(rem) < 4 || q >= uint32(leaves) { //nolint:gosec // leaves in [2, lmsMaxLeaves]
		return false
	}
	binary.BigEndian.PutUint32(rem[0:4], uint32(p.lmsType))
	rem = rem[4:]
	nodeIdx := uint32(leaves) + q //nolint:gosec // leaves <= 2^25
	for range h {
		sib, parent, _, stepOK := lmsAuthStepCore(nodeIdx, leaves)
		dst, nextRem, okRem := takeBytes(rem, m)
		sibNode := nodeSlice(tree, int(sib), m)
		if !stepOK || !okRem || sibNode == nil {
			return false
		}
		copy(dst, sibNode)
		rem = nextRem
		nodeIdx = parent
	}
	return len(rem) == 0
}

func writeOTSChains(p Parameters, rem []byte, mat treeMat, qAndHash otsSignIn) ([]byte, bool) {
	m := p.m
	if m <= 0 || m > 32 {
		return nil, false
	}
	var tmp [32]byte
	defer subtleext.Clear32(&tmp)
	for i := range p.p {
		d, okC := lmsCoefCore(qAndHash.qHash, i, p.w)
		if !okC || len(rem) < m {
			return nil, false
		}
		a := int(d)
		c := otsCoord{q: qAndHash.q, i: uint16(i & 0xFFFF)}
		deriveOTSChainStart(p, tmp[:m], mat, c)
		for j := range a {
			c.j = byte(j & 0xFF)
			otsChainStep(p, tmp[:m], mat.id, c)
		}
		copy(rem[:m], tmp[:m])
		rem = rem[m:]
	}
	return rem, true
}

type otsSignIn struct {
	q     uint32
	qHash []byte
}

func putU32Pair(dst []byte, a, b uint32) ([]byte, bool) {
	if len(dst) < 8 {
		return nil, false
	}
	binary.BigEndian.PutUint32(dst[0:4], a)
	binary.BigEndian.PutUint32(dst[4:8], b)
	return dst[8:], true
}

func readU32Pair(src []byte) (a, b uint32, tail []byte, ok bool) {
	if len(src) < 8 {
		return 0, 0, nil, false
	}
	return binary.BigEndian.Uint32(src[0:4]), binary.BigEndian.Uint32(src[4:8]), src[8:], true
}

func computeLMSSigHash(p Parameters, id []byte, q uint32, cRandMsg [2][]byte) ([34]byte, bool) {
	m := p.m
	if m <= 0 || m > 32 {
		return [34]byte{}, false
	}
	var qBuf [4]byte
	var dMesg [2]byte
	binary.BigEndian.PutUint32(qBuf[:], q)
	binary.BigEndian.PutUint16(dMesg[:], dMESG)

	var qHash [34]byte
	hashSum(p, qHash[:m], id, qBuf[:], dMesg[:], cRandMsg[0], cRandMsg[1])
	csum, okCS := lmsChecksumCore(qHash[:m], p.m, p.w, p.ls)
	if !okCS {
		return [34]byte{}, false
	}
	binary.BigEndian.PutUint16(qHash[m:m+2], csum)
	return qHash, true
}

func writeLMSSigHeader(sig []byte, p Parameters, q uint32, cRand []byte) ([]byte, bool) {
	tail, ok1 := putU32Pair(sig, q, uint32(p.otsType))
	cDst, rem, ok2 := takeBytes(tail, p.m)
	if !ok1 || !ok2 {
		return nil, false
	}
	copy(cDst, cRand)
	return rem, true
}

func prepareSingleTreeSign(p Parameters, mat treeMat, cRandIn []byte) (id, cRand []byte, sigSize int, ok bool) {
	m := p.m
	_, _, sigSize, _, okSizes := lmsSizesCore(p.dims())
	id, _, okID := takeBytes(mat.id, idSize)
	cRand, _, okCR := takeBytes(cRandIn, m)
	if !okSizes || !okID || !okCR || len(mat.seed) < m {
		return nil, nil, 0, false
	}
	return id, cRand, sigSize, true
}

func signSingleTree(p Parameters, mat treeMat, q uint32, cRandMsg [2][]byte) ([]byte, bool) {
	m := p.m
	id, cRand, singleSigSize, okPrep := prepareSingleTreeSign(p, mat, cRandMsg[0])
	if !okPrep || m <= 0 || m > 32 {
		return nil, false
	}
	qHash, okHash := computeLMSSigHash(p, id, q, [2][]byte{cRand, cRandMsg[1]})
	if !okHash {
		return nil, false
	}

	sig := make([]byte, singleSigSize)
	rem, okHdr := writeLMSSigHeader(sig, p, q, cRand)
	if !okHdr {
		subtleext.ClearBytes(sig)
		return nil, false
	}
	rem, okOTS := writeOTSChains(p, rem, mat, otsSignIn{q: q, qHash: qHash[:m+2]})
	if !okOTS || !writeAuthPath(p, rem, mat.tree, q) {
		subtleext.ClearBytes(sig)
		return nil, false
	}
	return sig, true
}

type otsVerifyIn struct {
	id    []byte
	qHash []byte
	rem   []byte
	q     uint32
}

type otsChainSpan struct {
	coord    otsCoord
	start    int32
	remSteps int32
}

func advanceOTSChainSteps(p Parameters, buf, id []byte, span otsChainSpan) {
	c := span.coord
	for j := int(span.start); j < int(span.start)+int(span.remSteps); j++ {
		c.j = byte(j & 0xFF)
		otsChainStep(p, buf, id, c)
	}
}

func validOTSDims(m, pp int) bool {
	return m > 0 && m <= 32 && pp > 0 && pp <= 67
}

func recoverOTSPKHelper(p Parameters, kcOut *[32]byte, in otsVerifyIn) ([]byte, bool) {
	m, pp := p.m, p.p
	if !validOTSDims(m, pp) {
		return nil, false
	}
	var zAll [67 * 32]byte
	zRem := zAll[:pp*m]
	var tmp [32]byte
	rem := in.rem
	for i := range pp {
		if len(rem) < m || len(zRem) < m {
			return nil, false
		}
		d, okC := lmsCoefCore(in.qHash, i, p.w)
		start, remSteps, spanOK := lmsChainVerifySpanCore(int(d), p.w)
		if !okC || !spanOK {
			return nil, false
		}
		copy(tmp[:m], rem[:m])
		rem = rem[m:]
		advanceOTSChainSteps(p, tmp[:m], in.id, otsChainSpan{
			coord:    otsCoord{q: in.q, i: uint16(i & 0xFFFF)},
			start:    int32(start & 0xFF),
			remSteps: int32(remSteps & 0xFF),
		})
		copy(zRem[:m], tmp[:m])
		zRem = zRem[m:]
	}
	var qBuf [4]byte
	var dPblc [2]byte
	binary.BigEndian.PutUint32(qBuf[:], in.q)
	binary.BigEndian.PutUint16(dPblc[:], dPBLC)
	hashSum(p, kcOut[:m], in.id, qBuf[:], dPblc[:], zAll[:pp*m])
	return rem, true
}

type authWalkIn struct {
	id      []byte
	rem     []byte
	nodeIdx uint32
}

func walkAuthPathToRoot(p Parameters, cur *[32]byte, in authWalkIn) bool {
	m := p.m
	leaves, _, ok := lmsTreeBufferBytesCore(p.h, m)
	if !ok || m <= 0 || m > 32 {
		return false
	}
	var dIntr [2]byte
	var rBuf [4]byte
	binary.BigEndian.PutUint16(dIntr[:], dINTR)
	rem := in.rem
	nodeIdx := in.nodeIdx
	for range p.h {
		_, parent, isRight, stepOK := lmsAuthStepCore(nodeIdx, leaves)
		if !stepOK || len(rem) < m {
			return false
		}
		sib := rem[:m]
		rem = rem[m:]
		binary.BigEndian.PutUint32(rBuf[:], parent)
		if isRight {
			hashSum(p, cur[:m], in.id, rBuf[:], dIntr[:], sib, cur[:m])
		} else {
			hashSum(p, cur[:m], in.id, rBuf[:], dIntr[:], cur[:m], sib)
		}
		nodeIdx = parent
	}
	return true
}

func validSingleTreePKHeader(p Parameters, pkRaw []byte) bool {
	_, singlePK, _, _, ok := lmsSizesCore(p.dims())
	if !ok || len(pkRaw) != singlePK {
		return false
	}
	gotLMS, ok1 := lmsReadU32BECore(pkRaw, 0)
	gotOTS, ok2 := lmsReadU32BECore(pkRaw, 4)
	return ok1 && ok2 && LMSType(gotLMS) == p.lmsType && LMOTSType(gotOTS) == p.otsType
}

type parsedSingleTreeSig struct {
	q     uint32
	id    []byte
	root  []byte
	cRand []byte
	rem   []byte
}

func splitPKIDAndRoot(pkRaw []byte, m int) (id, root []byte, ok bool) {
	_, pkTail, ok1 := takeBytes(pkRaw, 8)
	id, rootTail, ok2 := takeBytes(pkTail, idSize)
	root, _, ok3 := takeBytes(rootTail, m)
	return id, root, ok1 && ok2 && ok3
}

func splitSigCRandAndRem(sig []byte, cOff, otsOff int, okLay bool) (cRand, rem []byte, ok bool) {
	if !okLay {
		return nil, nil, false
	}
	cRand, ok1 := sliceRange(sig, cOff, otsOff)
	rem, ok2 := sliceRange(sig, otsOff, len(sig))
	return cRand, rem, ok1 && ok2
}

func parseSingleTreeSigHeader(p Parameters, pkRaw, sig []byte) (parsedSingleTreeSig, bool) {
	if !validSingleTreePKHeader(p, pkRaw) || len(sig) > lmsMaxTreeBytes {
		return parsedSingleTreeSig{}, false
	}
	q, otsT, _, ok1 := readU32Pair(sig)
	leaves, _, okL := lmsTreeBufferBytesCore(p.h, p.m)
	if !ok1 || !okL {
		return parsedSingleTreeSig{}, false
	}
	cOff, otsOff, _, _, _, _, okLay := lmsSingleTreeSigLayoutCore(p.dims(), lmsSigLayoutQuery{
		sigLen: int32(len(sig)),   //nolint:gosec // bounded <= lmsMaxTreeBytes
		pkLen:  int32(len(pkRaw)), //nolint:gosec // validSingleTreePKHeader checks len(pkRaw) <= 56
		q:      q,
		leaves: int32(leaves), //nolint:gosec // leaves in [2, lmsMaxLeaves]
	})
	id, root, ok3 := splitPKIDAndRoot(pkRaw, p.m)
	cRand, rem, okSlice := splitSigCRandAndRem(sig, cOff, otsOff, okLay)
	if !ok3 || !okSlice || LMOTSType(otsT) != p.otsType {
		return parsedSingleTreeSig{}, false
	}
	return parsedSingleTreeSig{q: q, id: id, root: root, cRand: cRand, rem: rem}, true
}

func verifySingleTree(p Parameters, pkRaw, msg, sig []byte) bool {
	s, ok := parseSingleTreeSigHeader(p, pkRaw, sig)
	if !ok {
		return false
	}
	m := p.m
	if m <= 0 || m > 32 {
		return false
	}
	q, id, root, cRand, rem := s.q, s.id, s.root, s.cRand, s.rem

	var qBuf [4]byte
	var dMesg, dLeaf [2]byte
	binary.BigEndian.PutUint32(qBuf[:], q)
	binary.BigEndian.PutUint16(dMesg[:], dMESG)
	binary.BigEndian.PutUint16(dLeaf[:], dLEAF)

	var qHash [34]byte
	hashSum(p, qHash[:m], id, qBuf[:], dMesg[:], cRand, msg)
	csum, okCS := lmsChecksumCore(qHash[:m], p.m, p.w, p.ls)
	if !okCS {
		return false
	}
	binary.BigEndian.PutUint16(qHash[m:m+2], csum)

	var kc [32]byte
	rem, ok = recoverOTSPKHelper(p, &kc, otsVerifyIn{id: id, qHash: qHash[:m+2], rem: rem, q: q})
	if !ok || len(rem) < 4 || LMSType(binary.BigEndian.Uint32(rem[0:4])) != p.lmsType {
		return false
	}
	nodeIdx := (uint32(1) << uint8(p.h&31)) + q
	var rBuf [4]byte
	binary.BigEndian.PutUint32(rBuf[:], nodeIdx)
	var cur [32]byte
	hashSum(p, cur[:m], id, rBuf[:], dLeaf[:], kc[:m])
	if !walkAuthPathToRoot(p, &cur, authWalkIn{id: id, rem: rem[4:], nodeIdx: nodeIdx}) {
		return false
	}
	return subtle.ConstantTimeCompare(cur[:m], root) == 1
}
