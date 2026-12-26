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

func wShiftLog(w int) uint8 {
	switch w {
	case 1:
		return 3
	case 2:
		return 2
	case 4:
		return 1
	default:
		return 0
	}
}

func coef(s []byte, i, w int) uint32 {
	sh := wShiftLog(w)
	elemsMask := (1 << sh) - 1
	byteIdx := i >> sh
	if byteIdx < 0 || byteIdx >= len(s) {
		return 0
	}
	b := s[byteIdx]
	shift := uint8(((elemsMask - (i & elemsMask)) * w) & 7)
	mask := uint32((1 << uint8(w&15)) - 1)
	return (uint32(b) >> shift) & mask
}

func checksum(p Parameters, q []byte) uint16 {
	var sum uint32
	u := p.m << wShiftLog(p.w)
	maxDigit := uint32((1 << uint8(p.w&15)) - 1)
	for i := range u {
		sum += maxDigit - coef(q, i, p.w)
	}
	return uint16((sum << uint8(p.ls&15)) & 0xFFFF)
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
	if idx < 0 || m <= 0 {
		return nil
	}
	start := idx * m
	if start < 0 || start > len(nodes) {
		return nil
	}
	rem := nodes[start:]
	if len(rem) < m {
		return nil
	}
	return rem[:m]
}

func buildMerkleTree(p Parameters, id, seed []byte) []byte {
	m := p.m
	if m <= 0 || m > 32 || len(id) < idSize || p.h <= 0 || p.h > 25 {
		return nil
	}
	leaves := 1 << uint8(p.h&31)
	nodes := make([]byte, 2*leaves*m)
	var dLeaf, dIntr [2]byte
	binary.BigEndian.PutUint16(dLeaf[:], dLEAF)
	binary.BigEndian.PutUint16(dIntr[:], dINTR)
	var rBuf [4]byte
	var otsPK [32]byte
	mat := treeMat{id: id, seed: seed}

	for q := range leaves {
		otsPublicKey(p, otsPK[:m], mat, uint32(q&0x7FFFFFFF))
		r := leaves + q
		binary.BigEndian.PutUint32(rBuf[:], uint32(r&0x7FFFFFFF))
		hashSum(p, nodeSlice(nodes, r, m), id[:idSize], rBuf[:], dLeaf[:], otsPK[:m])
	}
	for r := leaves - 1; r >= 1; r-- {
		binary.BigEndian.PutUint32(rBuf[:], uint32(r&0x7FFFFFFF))
		hashSum(p, nodeSlice(nodes, r, m), id[:idSize], rBuf[:], dIntr[:], nodeSlice(nodes, 2*r, m), nodeSlice(nodes, 2*r+1, m))
	}
	subtleext.Clear32(&otsPK)
	return nodes
}

func writeAuthPath(p Parameters, rem, tree []byte, q uint32) {
	m, h := p.m, p.h
	if h <= 0 || h > 25 || m <= 0 || len(rem) < 4 {
		return
	}
	binary.BigEndian.PutUint32(rem[0:4], uint32(p.lmsType))
	rem = rem[4:]
	nodeIdx := (1 << uint8(h&31)) + int(q)
	for range h {
		if len(rem) < m {
			break
		}
		copy(rem[:m], nodeSlice(tree, nodeIdx^1, m))
		rem = rem[m:]
		nodeIdx >>= 1
	}
}

func writeOTSChains(p Parameters, rem []byte, mat treeMat, qAndHash otsSignIn) []byte {
	m := p.m
	if m <= 0 || m > 32 {
		return rem
	}
	var tmp [32]byte
	for i := range p.p {
		a := int(coef(qAndHash.qHash, i, p.w))
		c := otsCoord{q: qAndHash.q, i: uint16(i & 0xFFFF)}
		deriveOTSChainStart(p, tmp[:m], mat, c)
		for j := range a {
			c.j = byte(j & 0xFF)
			otsChainStep(p, tmp[:m], mat.id, c)
		}
		if len(rem) < m {
			break
		}
		copy(rem[:m], tmp[:m])
		rem = rem[m:]
	}
	subtleext.Clear32(&tmp)
	return rem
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

func signSingleTree(p Parameters, mat treeMat, q uint32, cRandMsg [2][]byte) []byte {
	m, pp, h := p.m, p.p, p.h
	id, _, okID := takeBytes(mat.id, idSize)
	cRand, _, okCR := takeBytes(cRandMsg[0], m)
	if m <= 0 || m > 32 || !okID || !okCR || pp <= 0 || h <= 0 {
		return nil
	}
	var qBuf [4]byte
	var dMesg [2]byte
	binary.BigEndian.PutUint32(qBuf[:], q)
	binary.BigEndian.PutUint16(dMesg[:], dMESG)

	var qHash [34]byte
	hashSum(p, qHash[:m], id, qBuf[:], dMesg[:], cRand, cRandMsg[1])
	binary.BigEndian.PutUint16(qHash[m:m+2], checksum(p, qHash[:m]))

	sig := make([]byte, 4+(4+m+pp*m)+4+h*m)
	tail, ok1 := putU32Pair(sig, q, uint32(p.otsType))
	cDst, rem, ok2 := takeBytes(tail, m)
	if !ok1 || !ok2 {
		return sig
	}
	copy(cDst, cRand)

	rem = writeOTSChains(p, rem, mat, otsSignIn{q: q, qHash: qHash[:m+2]})
	writeAuthPath(p, rem, mat.tree, q)
	return sig
}

type otsVerifyIn struct {
	id    []byte
	qHash []byte
	rem   []byte
	q     uint32
}

func recoverOTSPKHelper(p Parameters, kcOut *[32]byte, in otsVerifyIn) ([]byte, bool) {
	m, pp := p.m, p.p
	if m <= 0 || m > 32 || pp <= 0 || pp > 67 {
		return nil, false
	}
	maxSteps := (1 << uint8(p.w&15)) - 1
	var zAll [67 * 32]byte
	zRem := zAll[:pp*m]
	var tmp [32]byte
	rem := in.rem
	for i := range pp {
		if len(rem) < m || len(zRem) < m {
			return nil, false
		}
		a := int(coef(in.qHash, i, p.w))
		copy(tmp[:m], rem[:m])
		rem = rem[m:]
		c := otsCoord{q: in.q, i: uint16(i & 0xFFFF)}
		for j := a; j < maxSteps; j++ {
			c.j = byte(j & 0xFF)
			otsChainStep(p, tmp[:m], in.id, c)
		}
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
	if m <= 0 || m > 32 {
		return false
	}
	var dIntr [2]byte
	var rBuf [4]byte
	binary.BigEndian.PutUint16(dIntr[:], dINTR)
	rem := in.rem
	nodeIdx := in.nodeIdx
	for range p.h {
		if len(rem) < m {
			return false
		}
		sib := rem[:m]
		rem = rem[m:]
		parent := nodeIdx >> 1
		binary.BigEndian.PutUint32(rBuf[:], parent)
		if nodeIdx&1 == 1 {
			hashSum(p, cur[:m], in.id, rBuf[:], dIntr[:], sib, cur[:m])
		} else {
			hashSum(p, cur[:m], in.id, rBuf[:], dIntr[:], cur[:m], sib)
		}
		nodeIdx = parent
	}
	return true
}

func validSingleTreePKHeader(p Parameters, pkRaw []byte) bool {
	if p.m <= 0 || p.m > 32 || p.p <= 0 || p.p > 67 || p.h <= 0 || p.h > 25 || len(pkRaw) != 24+p.m {
		return false
	}
	return LMSType(binary.BigEndian.Uint32(pkRaw[0:4])) == p.lmsType &&
		LMOTSType(binary.BigEndian.Uint32(pkRaw[4:8])) == p.otsType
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

func parseSingleTreeSigHeader(p Parameters, pkRaw, sig []byte) (parsedSingleTreeSig, bool) {
	if !validSingleTreePKHeader(p, pkRaw) {
		return parsedSingleTreeSig{}, false
	}
	m := p.m
	if len(sig) != 4+(4+m+p.p*m)+4+p.h*m {
		return parsedSingleTreeSig{}, false
	}
	q, otsT, tail, ok1 := readU32Pair(sig)
	cRand, rem, ok2 := takeBytes(tail, m)
	id, root, ok3 := splitPKIDAndRoot(pkRaw, m)
	if !ok1 || !ok2 || !ok3 || q >= uint32(1)<<uint8(p.h&31) || LMOTSType(otsT) != p.otsType {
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
	binary.BigEndian.PutUint16(qHash[m:m+2], checksum(p, qHash[:m]))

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
