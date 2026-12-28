package mceliece

import (
	"encoding/binary"
	"math/bits"

	"gosuda.org/pqc/conservative/internal/keccak"
	"gosuda.org/pqc/conservative/internal/subtleext"
)

func sampleDistinctPositions(p Parameters, xof *keccak.Sponge, pos *[maxT]uint16) {
	t := p.t
	mask := uint16((p.q - 1) & 0xFFFF)
	var b2 [2]byte
	for {
		count := 0
		for count < t {
			xof.Read(b2[:])
			v := binary.LittleEndian.Uint16(b2[:]) & mask
			if int(v) < p.n && count >= 0 && count < len(pos) {
				pos[count] = v
				count++
			}
		}
		if !hasDuplicatePos(pos, t) {
			return
		}
	}
}

func hasDuplicatePos(pos *[maxT]uint16, t int) bool {
	n := min(max(t, 0), len(pos))
	s := pos[:n]
	var dup uint8
	for i, pi := range s {
		for _, pj := range s[i+1:] {
			dup |= 1 ^ subtleext.IsNonZeroU32(uint32(pi^pj))
		}
	}
	return dup != 0
}

func sampleFixedWeightE(p Parameters, eOut []byte, seed *[EncapsSeedSize]byte) {
	t := p.t
	nBytes := p.n >> 3
	if t <= 0 || t > maxT || nBytes <= 0 || nBytes > len(eOut) {
		return
	}
	xof := keccak.NewSHAKE256()
	xof.Write([]byte("gosuda.pqc.mceliece.fw.v1"))
	xof.Write(seed[:])
	defer xof.Zeroize()

	var pos [maxT]uint16
	sampleDistinctPositions(p, &xof, &pos)
	clear(eOut[:nBytes])
	for idx := range nBytes {
		var bv byte
		for k := range t {
			targetByte := pos[k] >> 3
			bitVal := byte(1) << uint8(pos[k]&7)
			eq := 1 ^ subtleext.IsNonZeroU32(uint32(idx&0xFFFF)^uint32(targetByte))
			bv |= bitVal & subtleext.SelectMaskU8(eq)
		}
		eOut[idx] = bv
	}
	clear(pos[:])
}

func extractShiftedTail(eTail, eBytes []byte, start int, eShift uint8) {
	if start < 0 {
		return
	}
	for b := range eTail {
		idx := start + b
		if idx < 0 || idx >= len(eBytes) {
			break
		}
		v := eBytes[idx] >> eShift
		if idx+1 < len(eBytes) {
			v |= eBytes[idx+1] << (8 - eShift)
		}
		eTail[b] = v
	}
}

func extractETail(p Parameters, eTail *[maxNBytes]byte, eBytes []byte) {
	rowB, nBytes := p.pkRowBytes, p.n>>3
	if rowB <= 0 || rowB > maxNBytes || nBytes <= 0 || nBytes > len(eBytes) {
		return
	}
	eTailStart := p.mt >> 3
	eShift := uint8(p.mt & 7)
	if eShift == 0 {
		_, tail, ok1 := takeBytes(eBytes[:nBytes], eTailStart)
		part, _, ok2 := takeBytes(tail, rowB)
		if ok1 && ok2 {
			copy(eTail[:rowB], part)
		}
		return
	}
	extractShiftedTail(eTail[:rowB], eBytes[:nBytes], eTailStart, eShift)
}

func dotParityGF2(row, vec []byte) uint8 {
	var parity uint8
	for len(row) >= 8 && len(vec) >= 8 {
		rw := binary.LittleEndian.Uint64(row[:8])
		ew := binary.LittleEndian.Uint64(vec[:8])
		parity ^= uint8(bits.OnesCount64(rw&ew) & 1)
		row, vec = row[8:], vec[8:]
	}
	rem := min(len(row), len(vec))
	row, vec = row[:rem], vec[:rem]
	for i := range row {
		parity ^= uint8(bits.OnesCount8(row[i]&vec[i]) & 1)
	}
	return parity
}

type syndromeBufs struct {
	ctOut  []byte
	pkRaw  []byte
	eBytes []byte
	eTail  []byte
}

func computeSyndrome(p Parameters, ctOut, pkRaw, eBytes []byte) {
	sl, ok := computeMcElieceSyndromeLayoutCore(p.id, len(ctOut), len(pkRaw), len(eBytes))
	ctB, rowB, nBytes := int(sl.CTBytes), int(sl.PKRowBytes), int(sl.NBytes)
	if !ok || ctB <= 0 || ctB > len(ctOut) || rowB <= 0 || rowB > maxNBytes || nBytes <= 0 || nBytes > len(eBytes) {
		return
	}
	clear(ctOut[:ctB])
	var eTail [maxNBytes]byte
	extractETail(p, &eTail, eBytes)
	accumSyndromeRows(syndromeBufs{ctOut: ctOut, pkRaw: pkRaw, eBytes: eBytes, eTail: eTail[:rowB]}, int(sl.MT))
	subtleext.ClearBytes(eTail[:rowB])
}

func accumSyndromeRows(b syndromeBufs, mt int) {
	eTail, eBytes, ctOut := b.eTail, b.eBytes, b.ctOut
	rowB := len(eTail)
	remPK := b.pkRaw
	for r := range mt {
		rByte := r >> 3
		if rByte < 0 || rByte >= len(eBytes) || rByte >= len(ctOut) || len(remPK) < rowB {
			break
		}
		bit := ((eBytes[rByte] >> uint8(r&7)) & 1) ^ dotParityGF2(remPK[:rowB], eTail)
		remPK = remPK[rowB:]
		ctOut[rByte] |= bit << uint8(r&7)
	}
}

func hashSession(out *[SharedKeySize]byte, okByte byte, preimage, ct []byte) {
	xof := keccak.NewSHAKE256()
	var b [1]byte
	b[0] = okByte
	xof.Write(b[:])
	xof.Write(preimage)
	xof.Write(ct)
	xof.Read(out[:])
	xof.Zeroize()
}

type decapKeySnap struct {
	g     [maxT + 1]uint16
	cbits []byte
	s     [maxNBytes]byte
}

func recoverSupport(p Parameters, support *[maxQ]uint16, cbits []byte) {
	q, n, ok := validateMcElieceSupportBoundsCore(p.id, len(support), len(cbits))
	if !ok || q <= 0 || q > maxQ || n <= 0 || n > q {
		return
	}
	for i := range q {
		support[i] = uint16(i & 0xFFFF)
	}
	applyBenes(p.m, support[:q], cbits)
	for i := range n {
		support[i] = bitReverseM(support[i], p.m)
	}
}

func evaluateErrorVector(p Parameters, eBytes *[maxNBytes]byte, revC, support []uint16) uint32 {
	var wt uint32
	for i, alpha := range support {
		ev := gfEvalPoly(p, revC, alpha)
		isRoot := 1 ^ subtleext.IsNonZeroU32(uint32(ev))
		wt += uint32(isRoot)
		if bIdx := i >> 3; bIdx < maxNBytes {
			eBytes[bIdx] |= isRoot << uint8(i&7)
		}
	}
	return wt
}

func verifyDecodedSyndrome(p Parameters, synds [2][]uint16, ct []byte, wt uint32) uint8 {
	t, ctB := p.t, p.ctBytes
	var diff uint32
	diff |= wt ^ uint32(t&0xFFFF)
	if rem := p.mt & 7; rem != 0 && ctB > 0 && ctB <= len(ct) {
		diff |= uint32(ct[ctB-1] & (byte(0xFF) << uint8(rem)))
	}
	n := min(len(synds[0]), len(synds[1]))
	s0, s1 := synds[0][:n], synds[1][:n]
	for j := range s0 {
		diff |= uint32(s0[j] ^ s1[j])
	}
	return 1 ^ subtleext.IsNonZeroU32(diff)
}

func reversePoly(dst, src []uint16) {
	n := min(len(dst), len(src))
	dst, src = dst[:n], src[:n]
	for i := range dst {
		if j := uint(len(src) - 1 - i); j < uint(len(src)) {
			dst[i] = src[j]
		}
	}
}

func decapsCore(p Parameters, out *[SharedKeySize]byte, ct []byte, snap *decapKeySnap) {
	q, n, ctB := p.q, p.n, p.ctBytes
	if q <= 0 || q > maxQ || n <= 0 || n > q || ctB <= 0 || ctB > maxCTBytes || len(ct) < ctB {
		return
	}
	var support [maxQ]uint16
	recoverSupport(p, &support, snap.cbits)
	defer clear(support[:q])

	var vBytes [maxNBytes]byte
	vSlice := vBytes[:ctB]
	copy(vSlice, ct[:ctB])
	if rem := p.mt & 7; rem != 0 {
		vSlice[len(vSlice)-1] &= (byte(1) << uint8(rem)) - 1
	}
	decapsSolveAndHash(p, out, decapSolveIn{ct: ct[:ctB], vBytes: &vBytes, support: support[:n], snap: snap})
	subtleext.ClearBytes(vBytes[:])
}

type decapSolveIn struct {
	ct      []byte
	vBytes  *[maxNBytes]byte
	support []uint16
	snap    *decapKeySnap
}

func decapsSolveAndHash(p Parameters, out *[SharedKeySize]byte, in decapSolveIn) {
	t, nBytes := p.t, p.n>>3
	if t <= 0 || t > maxT || nBytes <= 0 || nBytes > maxNBytes {
		return
	}
	var synd, syndCheck [2 * maxT]uint16
	computeGoppaSyndromes(p, synd[:2*t], goppaSyndIn{g: in.snap.g[:t+1], support: in.support, vec: in.vBytes[:nBytes]})

	var cPoly, revC [maxT + 1]uint16
	berlekampMasseyCT(p, cPoly[:t+1], synd[:2*t])
	reversePoly(revC[:t+1], cPoly[:t+1])

	var eBytes, preimage [maxNBytes]byte
	wt := evaluateErrorVector(p, &eBytes, revC[:t+1], in.support)
	computeGoppaSyndromes(p, syndCheck[:2*t], goppaSyndIn{g: in.snap.g[:t+1], support: in.support, vec: eBytes[:nBytes]})
	valid := verifyDecodedSyndrome(p, [2][]uint16{synd[:2*t], syndCheck[:2*t]}, in.ct, wt)

	copy(preimage[:nBytes], in.snap.s[:nBytes])
	subtleext.CopySlice(valid, preimage[:nBytes], eBytes[:nBytes])
	hashSession(out, valid, preimage[:nBytes], in.ct)

	clear(synd[:2*t])
	clear(syndCheck[:2*t])
	clear(cPoly[:])
	clear(revC[:])
	subtleext.ClearBytes(eBytes[:nBytes])
	subtleext.ClearBytes(preimage[:nBytes])
}

type goppaSyndIn struct {
	g       []uint16
	support []uint16
	vec     []byte
}

func accumGoppaSyndromes(p Parameters, syndOut, support []uint16, in goppaSyndIn) {
	for i := range support {
		bIdx := i >> 3
		if bIdx >= len(in.vec) {
			break
		}
		bit := (in.vec[bIdx] >> uint8(i&7)) & 1
		mask := subtleext.SelectMaskU16(uint16(bit))
		alpha := support[i]
		gv := gfEvalPoly(p, in.g, alpha)
		invG2 := gfInv(p, gfMul(p, gv, gv))
		cur := invG2 & mask
		for j := range syndOut {
			syndOut[j] ^= cur
			cur = gfMul(p, cur, alpha)
		}
	}
}

func computeGoppaSyndromes(p Parameters, syndOut []uint16, in goppaSyndIn) {
	t, t2, ok := validateMcElieceBMBoundsCore(p.id, len(in.g), len(syndOut))
	n := p.n
	if !ok || t <= 0 || t > maxT || t2 <= 0 || n <= 0 || len(syndOut) < t2 || len(in.support) < n {
		return
	}
	syndOut = syndOut[:t2]
	support := in.support[:n]
	clear(syndOut)
	accumGoppaSyndromes(p, syndOut, support, in)
}
