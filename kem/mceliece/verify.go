package mceliece

import (
	"crypto/rand"
	"encoding/binary"
	"math/bits"

	"gosuda.org/pqc/internal/keccak"
	"gosuda.org/pqc/internal/secretmem"
	"gosuda.org/pqc/internal/subtleext"
)

func validCMask(params Parameters, skEncoding []byte) bool {
	if len(skEncoding) < 40 {
		return false
	}
	cMask := binary.LittleEndian.Uint64(skEncoding[32:40])
	if params.semiSys {
		return bits.OnesCount64(cMask) == 32
	}
	// v0.3.0 used all ones for systematic keys. Keep those expanded keys importable.
	return cMask == systematicPivotMask || cMask == ^uint64(0)
}

func (sk *PrivateKey) verifyExpandedConsistency(params Parameters, pub *PublicKey) bool {
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	g := &sk.g
	var squareFree bool
	secretmem.Do(func() {
		squareFree = isGoppaPolySquareFree(params, g)
	})
	return squareFree && verifyPKSKFreivalds(params, sk, pub)
}

type polyElimTerm struct {
	shift uint16
	degB  uint16
	coef  uint16
}

func polyElimLead(p Parameters, a, b *[maxT + 1]uint16, term polyElimTerm) {
	degB := min(int(term.degB), maxT)
	shift := int(term.shift)
	bSlice := b[:degB+1]
	for j, bj := range bSlice {
		if idx := uint(j + shift); idx < uint(len(a)) {
			a[idx] ^= gfMul(p, term.coef, bj)
		}
	}
}

func reducePolyMod(p Parameters, a, b *[maxT + 1]uint16, degB int) int {
	degA := polyDeg(a, maxT)
	if degB < 0 || degB > maxT {
		return degA
	}
	invLead := gfInv(p, b[degB])
	for degA >= degB {
		if uint(degA) >= uint(len(a)) {
			break
		}
		polyElimLead(p, a, b, polyElimTerm{
			shift: uint16((degA - degB) & 0xFF),
			degB:  uint16(degB & 0xFF),
			coef:  gfMul(p, a[degA], invLead),
		})
		degA = polyDeg(a, degA-1)
	}
	return degA
}

func copyGoppaDeriv(dst, g *[maxT + 1]uint16, t int) {
	if t <= 0 || t > maxT {
		return
	}
	src := g[1 : t+1]
	out := dst[:len(src)]
	if len(out) < len(src) {
		return
	}
	for i, v := range src {
		if i&1 == 0 {
			out[i] = v
		}
	}
}

// isGoppaPolySquareFree checks gcd(g, g') == 1 in GF(2^m)[x] (characteristic 2: g'(x) = sum_{odd i} g_i x^{i-1}).
func isGoppaPolySquareFree(p Parameters, g *[maxT + 1]uint16) bool {
	_, t, ok := validateMcElieceGFParamsCore(p.id)
	if !ok || t <= 0 || t > maxT {
		return false
	}
	var a, b [maxT + 1]uint16
	defer subtleext.ClearU16(a[:])
	defer subtleext.ClearU16(b[:])
	copy(a[:t+1], g[:t+1])
	copyGoppaDeriv(&b, g, t)
	degA := polyDeg(&a, t)
	degB := polyDeg(&b, t)
	for degB >= 0 && degB <= maxT {
		degA = reducePolyMod(p, &a, &b, degB)
		a, b = b, a
		degA, degB = degB, degA
	}
	return degA == 0 && a[0] != 0
}

func polyDeg(f *[maxT + 1]uint16, hi int) int {
	if hi > maxT {
		hi = maxT
	}
	for i := hi; i >= 0; i-- {
		if f[i] != 0 {
			return i
		}
	}
	return -1
}

func fillFreivaldsRWords(rWords *[maxMT][2]uint64, mt int) {
	if mt <= 0 || mt > maxMT {
		return
	}
	var rSeed [32]byte
	_, _ = rand.Read(rSeed[:])
	rows := rWords[:mt]
	secretmem.Do(func() {
		xof := keccak.NewSHAKE256()
		xof.Write([]byte("gosuda.pqc.mceliece.freivalds.v1"))
		xof.Write(rSeed[:])
		subtleext.Clear32(&rSeed)

		var raw16 [16]byte
		for i := range rows {
			xof.Read(raw16[:])
			rows[i][0] = binary.LittleEndian.Uint64(raw16[0:8])
			rows[i][1] = binary.LittleEndian.Uint64(raw16[8:16])
		}
		xof.Zeroize()
		subtleext.ClearBytes(raw16[:])
	})
}

// verifyPKSKFreivalds verifies R * H_goppa * [T ; I_k] == 0 over GF(2) for a random 128-row
// binary matrix R using branch-free masked uint64 XORs (zero Gaussian elimination, zero DIV, zero BCE).
//
// +checklocksread:sk.mu
func verifyPKSKFreivalds(p Parameters, sk *PrivateKey, pub *PublicKey) bool {
	q, n, t := p.q, p.n, p.t
	if q <= 0 || q > maxQ || n <= 0 || n > q || t <= 0 || t > maxT {
		return false
	}
	var support, invG [maxQ]uint16
	defer subtleext.ClearU16(support[:q])
	supportSlice, invGSlice := support[:n], invG[:n]
	defer subtleext.ClearU16(invGSlice)
	g, cbits := sk.g[:t+1], sk.cbits
	var ok bool
	secretmem.Do(func() {
		recoverSupport(p, &support, cbits)
		ok = computeInvGEvals(p, g, supportSlice, invGSlice)
	})
	return ok && runFreivaldsCheck(p, supportSlice, invGSlice, pub.raw)
}

func runFreivaldsCheck(p Parameters, support, invG []uint16, pkRaw []byte) bool {
	mt, k := p.mt, p.k
	if mt <= 0 || mt > maxMT || k <= 0 || k > maxQ || mt+k != p.n || p.pkRowBytes <= 0 {
		return false
	}
	var rWords [maxMT][2]uint64
	defer clearFreivaldsPairs(rWords[:])
	fillFreivaldsRWords(&rWords, mt)

	var vL [maxMT][2]uint64
	defer clearFreivaldsPairs(vL[:])
	vR := new([maxQ][2]uint64)
	defer clearFreivaldsPairs(vR[:])

	projection := freivaldsProjIO{support: support, invG: invG, vL: &vL, vR: vR[:k]}
	var consistent bool
	secretmem.Do(func() {
		computeFreivaldsProj(p, &rWords, projection)
		accumulateFreivaldsT(p, &vL, projection.vR, pkRaw)
		consistent = freivaldsPairsZero(projection.vR)
	})
	return consistent
}

func freivaldsPairsZero(vR [][2]uint64) bool {
	var diff uint64
	for i := range vR {
		diff |= vR[i][0] | vR[i][1]
	}
	return diff == 0
}

func clearFreivaldsPairs(s [][2]uint64) {
	for i := range s {
		s[i][0] = 0
		s[i][1] = 0
	}
}

type freivaldsProjIO struct {
	support []uint16
	invG    []uint16
	vL      *[maxMT][2]uint64
	vR      [][2]uint64
}

func freivaldsRowXor(rWords *[maxMT][2]uint64, baseRow, m int, val uint16) (uint64, uint64) {
	var v0, v1 uint64
	for b := range m {
		row := baseRow + b
		if row >= 0 && row < maxMT {
			mask := uint64(0) - uint64((val>>uint8(b&15))&1)
			v0 ^= rWords[row][0] & mask
			v1 ^= rWords[row][1] & mask
		}
	}
	return v0, v1
}

func freivaldsEvalColumn(p Parameters, rWords *[maxMT][2]uint64, alpha, invGVal uint16) (uint64, uint64) {
	val := invGVal
	var v0, v1 uint64
	for j := range p.t {
		d0, d1 := freivaldsRowXor(rWords, j*p.m, p.m, val)
		v0 ^= d0
		v1 ^= d1
		val = gfMul(p, val, alpha)
	}
	return v0, v1
}

func computeFreivaldsProj(p Parameters, rWords *[maxMT][2]uint64, proj freivaldsProjIO) {
	mt := p.mt
	invG := proj.invG
	vL := proj.vL
	vR := proj.vR
	for c, alpha := range proj.support {
		if c >= len(invG) {
			break
		}
		v0, v1 := freivaldsEvalColumn(p, rWords, alpha, invG[c])
		if c < mt && c < maxMT {
			vL[c][0] = v0
			vL[c][1] = v1
		} else if rc := c - mt; rc >= 0 && rc < len(vR) {
			vR[rc][0] = v0
			vR[rc][1] = v1
		}
	}
}

func accumulateFreivaldsRow(vR [][2]uint64, rowBytes []byte, vl0, vl1 uint64) {
	for bi, tb := range rowBytes {
		baseCol := bi << 3
		for bit := range uint8(8) {
			col := baseCol + int(bit)
			if col < 0 || col >= len(vR) {
				break
			}
			mask := uint64(0) - uint64((tb>>bit)&1)
			vR[col][0] ^= vl0 & mask
			vR[col][1] ^= vl1 & mask
		}
	}
}

func accumulateFreivaldsT(p Parameters, vL *[maxMT][2]uint64, vR [][2]uint64, pkRaw []byte) {
	mt, rowB := p.mt, p.pkRowBytes
	if mt <= 0 || mt > maxMT || rowB <= 0 {
		return
	}
	remPK := pkRaw
	for r := range mt {
		if len(remPK) < rowB {
			break
		}
		accumulateFreivaldsRow(vR, remPK[:rowB], vL[r][0], vL[r][1])
		remPK = remPK[rowB:]
	}
}
