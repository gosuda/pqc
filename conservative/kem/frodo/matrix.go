package frodo

import (
	"crypto/aes"
	"crypto/cipher"
	"encoding/binary"

	"gosuda.org/pqc/conservative/internal/keccak"
	"gosuda.org/pqc/conservative/internal/kernels"
	"gosuda.org/pqc/conservative/internal/subtleext"
)

func frodoShake(p Parameters, out []byte, parts ...[]byte) {
	var s keccak.Sponge
	if p.useSHAKE256 {
		s = keccak.NewSHAKE256()
	} else {
		s = keccak.NewSHAKE128()
	}
	for _, pt := range parts {
		s.Write(pt)
	}
	s.Read(out)
	s.Zeroize()
}

// sampleNoise converts uniform little-endian uint16 samples into Frodo centered Gaussian noise
// in constant time using the parameter CDF table.
func sampleNoise(p Parameters, out []uint16, raw []byte) {
	cdf, cdfLen := p.cdf()
	if len(out) == 0 || cdfLen < 2 || cdfLen > len(cdf) {
		return
	}
	in := raw
	for i := range out {
		if len(in) < 2 {
			break
		}
		r := binary.LittleEndian.Uint16(in[:2])
		in = in[2:]
		t := r >> 1
		var sample uint16
		for z := range cdfLen - 1 {
			sample += uint16((uint32(cdf[z]) - uint32(t)) >> 31)
		}
		sign := uint16(0) - (r & 1)
		out[i] = (sign ^ sample) + (r & 1)
	}
}

type aTileGen struct {
	p     Parameters
	seedA *[lenSeedA]byte
	blk   cipher.Block
}

func newATileGen(p Parameters, seedA *[lenSeedA]byte) aTileGen {
	var blk cipher.Block
	if p.useAES {
		// seedA is fixed at 16 bytes (AES-128), so aes.NewCipher never fails.
		blk, _ = aes.NewCipher(seedA[:])
	}
	return aTileGen{p: p, seedA: seedA, blk: blk}
}

// genRowTile generates 4 consecutive rows [rowBase .. rowBase+3] of matrix A into tile[4][maxN].
// Stack usage is 4 * 1344 * 2 = 10.5 KiB (strictly < 32 KiB) with 0 heap allocations.
func (g aTileGen) genRowTile(tile *[4][maxN]uint16, rowBase int) {
	if g.p.useAES {
		genARowTileAES(g.p, tile, rowBase, g.blk)
		return
	}
	genARowTileSHAKE(g.p, tile, rowBase, g.seedA)
}

func genARowTileSHAKE(p Parameters, tile *[4][maxN]uint16, rowBase int, seedA *[lenSeedA]byte) {
	n := p.n
	if n <= 0 || n > maxN {
		return
	}
	var in [2 + lenSeedA]byte
	var rowBytes [2 * maxN]byte
	copy(in[2:], seedA[:])
	for r := range 4 {
		binary.LittleEndian.PutUint16(in[:2], uint16((rowBase+r)&0xFFFF))
		s := keccak.NewSHAKE128()
		s.Write(in[:])
		s.Read(rowBytes[:2*n])
		s.Zeroize()
		cur := rowBytes[:2*n]
		for j := range n {
			if len(cur) < 2 {
				break
			}
			tile[r][j] = binary.LittleEndian.Uint16(cur[:2])
			cur = cur[2:]
		}
	}
}

func genARowTileAES(p Parameters, tile *[4][maxN]uint16, rowBase int, blk cipher.Block) {
	n := p.n
	if n <= 0 || n > maxN {
		return
	}
	var pt, ct [16]byte
	for r := range 4 {
		binary.LittleEndian.PutUint16(pt[0:2], uint16((rowBase+r)&0xFFFF))
		dst := tile[r][:n]
		for j := 0; j < n && len(dst) >= 8; j += 8 {
			binary.LittleEndian.PutUint16(pt[2:4], uint16(j&0xFFFF))
			blk.Encrypt(ct[:], pt[:])
			dst[0] = binary.LittleEndian.Uint16(ct[0:2])
			dst[1] = binary.LittleEndian.Uint16(ct[2:4])
			dst[2] = binary.LittleEndian.Uint16(ct[4:6])
			dst[3] = binary.LittleEndian.Uint16(ct[6:8])
			dst[4] = binary.LittleEndian.Uint16(ct[8:10])
			dst[5] = binary.LittleEndian.Uint16(ct[10:12])
			dst[6] = binary.LittleEndian.Uint16(ct[12:14])
			dst[7] = binary.LittleEndian.Uint16(ct[14:16])
			dst = dst[8:]
		}
	}
}

func dotRow4(acc uint16, aRow, sRow []uint16) uint16 {
	for len(aRow) >= 4 && len(sRow) >= 4 {
		acc = kernels.FrodoMAC4x8Lane(acc, aRow[0], sRow[0], aRow[1], sRow[1], aRow[2], sRow[2], aRow[3], sRow[3])
		aRow = aRow[4:]
		sRow = sRow[4:]
	}
	return acc
}

type tileCtx struct {
	tile *[4][maxN]uint16
	row  int32
}

func (g aTileGen) mulAddASTile(out *[maxN * nBar]uint16, sT *[nBar][maxN]uint16, e *[maxN * nBar]uint16, tc tileCtx) {
	n := g.p.n
	row := int(tc.row)
	if n <= 0 || n > maxN || row < 0 || row > maxN-4 {
		return
	}
	for r := range 4 {
		i := row + r
		for col := range nBar {
			acc := dotRow4(e[i*nBar+col], tc.tile[r][:n], sT[col][:n])
			out[i*nBar+col] = acc & g.p.qMask
		}
	}
}

// mulAddASPlusE computes out = A * S + E (mod q) using 4-row tiles of A (0 allocs/op, < 16 KiB stack).
// S is stored transposed as sT[nBar][maxN] so each column of S is contiguous.
func (g aTileGen) mulAddASPlusE(out *[maxN * nBar]uint16, sT *[nBar][maxN]uint16, e *[maxN * nBar]uint16) {
	n := g.p.n
	if n <= 0 || n > maxN || n&3 != 0 {
		return
	}
	var tile [4][maxN]uint16
	for row := 0; row+4 <= n; row += 4 {
		g.genRowTile(&tile, row)
		g.mulAddASTile(out, sT, e, tileCtx{tile: &tile, row: int32(row & 0x7FFFFFFF)})
	}
	clear(tile[:])
}

type rowSpan struct {
	row int32
	n   int32
}

func mulAddSATile(out, sp *[nBar][maxN]uint16, tile *[4][maxN]uint16, span rowSpan) {
	row, n := int(span.row), int(span.n)
	if n <= 0 || n > maxN || row < 0 || row > maxN-4 {
		return
	}
	for m := range nBar {
		s0, s1, s2, s3 := sp[m][row], sp[m][row+1], sp[m][row+2], sp[m][row+3]
		for j := range n {
			out[m][j] = kernels.FrodoMAC4x8Lane(
				out[m][j],
				tile[0][j], s0,
				tile[1][j], s1,
				tile[2][j], s2,
				tile[3][j], s3,
			)
		}
	}
}

// mulAddSAPlusE computes out = S' * A + E' (mod q) using 4-row tiles of A (0 allocs/op, < 16 KiB stack).
// out and ep are nBar x n row-major ([nBar][maxN]uint16).
func (g aTileGen) mulAddSAPlusE(out, sp, ep *[nBar][maxN]uint16) {
	n := g.p.n
	if n <= 0 || n > maxN || n&3 != 0 {
		return
	}
	for m := range nBar {
		copy(out[m][:n], ep[m][:n])
	}
	var tile [4][maxN]uint16
	for row := 0; row+4 <= n; row += 4 {
		g.genRowTile(&tile, row)
		mulAddSATile(out, sp, &tile, rowSpan{row: int32(row & 0x7FFFFFFF), n: int32(n & 0x7FFFFFFF)})
	}
	for m := range nBar {
		for j := range n {
			out[m][j] &= g.p.qMask
		}
	}
	clear(tile[:])
}

// mulSB computes out[8x8] = sp[8xn] * b[nx8] (mod q).
func mulSB(p Parameters, out *[nBar * nBar]uint16, sp *[nBar][maxN]uint16, b *[maxN * nBar]uint16) {
	n := p.n
	if n <= 0 || n > maxN {
		return
	}
	for i := range nBar {
		for j := range nBar {
			var acc uint16
			for k := range n {
				acc += sp[i][k] * b[k*nBar+j]
			}
			out[i*nBar+j] = acc & p.qMask
		}
	}
}

// mulBS computes out[8x8] = bp[8xn] * s[nx8] (mod q), where s is stored transposed in sT[8][n].
func mulBS(p Parameters, out *[nBar * nBar]uint16, bp *[nBar][maxN]uint16, sT *[nBar][maxN]uint16) {
	n := p.n
	if n <= 0 || n > maxN {
		return
	}
	for i := range nBar {
		for j := range nBar {
			var acc uint16
			for k := range n {
				acc += bp[i][k] * sT[j][k]
			}
			out[i*nBar+j] = acc & p.qMask
		}
	}
}

// encodeMu encodes lenMu bytes into an 8x8 matrix of D-bit entries (shifted by D - B).
func encodeMu(p Parameters, out *[nBar * nBar]uint16, mu []byte) {
	extB := p.extBits
	if extB <= 0 || extB > 8 || p.dBits < extB {
		return
	}
	bBits := uint8(extB & 0xF)
	shift := uint8((p.dBits - extB) & 0xF)
	mask := uint16((1 << bBits) - 1)
	bitPos := 0
	for i := range nBar * nBar {
		var val uint16
		for b := range extB {
			byteIdx := bitPos >> 3
			bitOff := uint8(bitPos & 7)
			if byteIdx >= 0 && byteIdx < len(mu) {
				val |= uint16((mu[byteIdx]>>bitOff)&1) << uint8(b&7)
			}
			bitPos++
		}
		out[i] = (val & mask) << shift
	}
}

// decodeMu decodes an 8x8 matrix (mod q) back into lenMu bytes with nearest-integer rounding.
func decodeMu(p Parameters, muOut []byte, mat *[nBar * nBar]uint16) {
	extB := p.extBits
	if extB <= 0 || extB > 8 || p.dBits <= extB || p.lenMu <= 0 || p.lenMu > len(muOut) {
		return
	}
	clear(muOut[:p.lenMu])
	writeDecodedBits(p, muOut, mat)
}

func writeDecodedBits(p Parameters, muOut []byte, mat *[nBar * nBar]uint16) {
	extB := p.extBits
	if extB <= 0 || extB > 8 || p.dBits <= extB {
		return
	}
	shift := uint8((p.dBits - extB) & 0xF)
	roundBias := uint16(1) << (shift - 1)
	bMask := uint16((1 << uint8(extB&0xF)) - 1)
	bitPos := 0
	for i := range nBar * nBar {
		v := ((mat[i] + roundBias) >> shift) & bMask
		for b := range extB {
			byteIdx := bitPos >> 3
			bitOff := uint8(bitPos & 7)
			if byteIdx >= 0 && byteIdx < len(muOut) {
				muOut[byteIdx] |= byte((v>>uint8(b&7))&1) << bitOff
			}
			bitPos++
		}
	}
}

// packMatrix packs nEntries of dBits (15 or 16) in big-endian bit-stream order per ISO FrodoKEM.
func packMatrix(p Parameters, dst []byte, vals []uint16) {
	if p.dBits == 16 {
		out := dst
		for _, v := range vals {
			if len(out) < 2 {
				break
			}
			binary.BigEndian.PutUint16(out[:2], v)
			out = out[2:]
		}
		return
	}
	out := dst
	in := vals
	for len(in) >= 8 && len(out) >= 15 {
		v0 := in[0] & 0x7FFF
		v1 := in[1] & 0x7FFF
		v2 := in[2] & 0x7FFF
		v3 := in[3] & 0x7FFF
		v4 := in[4] & 0x7FFF
		v5 := in[5] & 0x7FFF
		v6 := in[6] & 0x7FFF
		v7 := in[7] & 0x7FFF
		in = in[8:]

		out[0] = byte((v0 >> 7) & 0xFF)
		out[1] = byte(((v0 << 1) | (v1 >> 14)) & 0xFF)
		out[2] = byte((v1 >> 6) & 0xFF)
		out[3] = byte(((v1 << 2) | (v2 >> 13)) & 0xFF)
		out[4] = byte((v2 >> 5) & 0xFF)
		out[5] = byte(((v2 << 3) | (v3 >> 12)) & 0xFF)
		out[6] = byte((v3 >> 4) & 0xFF)
		out[7] = byte(((v3 << 4) | (v4 >> 11)) & 0xFF)
		out[8] = byte((v4 >> 3) & 0xFF)
		out[9] = byte(((v4 << 5) | (v5 >> 10)) & 0xFF)
		out[10] = byte((v5 >> 2) & 0xFF)
		out[11] = byte(((v5 << 6) | (v6 >> 9)) & 0xFF)
		out[12] = byte((v6 >> 1) & 0xFF)
		out[13] = byte(((v6 << 7) | (v7 >> 8)) & 0xFF)
		out[14] = byte(v7 & 0xFF)
		out = out[15:]
	}
}

// unpackMatrix unpacks nEntries of dBits (15 or 16) from big-endian bit-stream order per ISO FrodoKEM.
func unpackMatrix(p Parameters, dst []uint16, src []byte) {
	if p.dBits == 16 {
		in := src
		for i := range dst {
			if len(in) < 2 {
				break
			}
			dst[i] = binary.BigEndian.Uint16(in[:2])
			in = in[2:]
		}
		return
	}
	in := src
	out := dst
	for len(out) >= 8 && len(in) >= 15 {
		b := in[:15]
		in = in[15:]
		out[0] = (uint16(b[0]) << 7) | (uint16(b[1]) >> 1)
		out[1] = ((uint16(b[1]) & 0x01) << 14) | (uint16(b[2]) << 6) | (uint16(b[3]) >> 2)
		out[2] = ((uint16(b[3]) & 0x03) << 13) | (uint16(b[4]) << 5) | (uint16(b[5]) >> 3)
		out[3] = ((uint16(b[5]) & 0x07) << 12) | (uint16(b[6]) << 4) | (uint16(b[7]) >> 4)
		out[4] = ((uint16(b[7]) & 0x0F) << 11) | (uint16(b[8]) << 3) | (uint16(b[9]) >> 5)
		out[5] = ((uint16(b[9]) & 0x1F) << 10) | (uint16(b[10]) << 2) | (uint16(b[11]) >> 6)
		out[6] = ((uint16(b[11]) & 0x3F) << 9) | (uint16(b[12]) << 1) | (uint16(b[13]) >> 7)
		out[7] = ((uint16(b[13]) & 0x7F) << 8) | uint16(b[14])
		out = out[8:]
	}
}

// ctEqualU16 returns 1 if a[:n] == b[:n] and 0 otherwise in constant time.
func ctEqualU16(a, b []uint16) uint8 {
	if len(a) != len(b) {
		return 0
	}
	var diff uint16
	for i := range a {
		diff |= a[i] ^ b[i]
	}
	return 1 ^ subtleext.IsNonZeroU32(uint32(diff))
}

func flattenNBarRows(dst *[nBar * maxN]uint16, src *[nBar][maxN]uint16, n int) {
	if n <= 0 || n > maxN {
		return
	}
	flatRem := dst[:nBar*n]
	for m := range nBar {
		if len(flatRem) < n {
			break
		}
		copy(flatRem[:n], src[m][:n])
		flatRem = flatRem[n:]
	}
}

func unflattenNBarRows(dst *[nBar][maxN]uint16, src *[nBar * maxN]uint16, n int) {
	if n <= 0 || n > maxN {
		return
	}
	flatRem := src[:nBar*n]
	for m := range nBar {
		if len(flatRem) < n {
			break
		}
		copy(dst[m][:n], flatRem[:n])
		flatRem = flatRem[n:]
	}
}

func sampleNBarRows(p Parameters, dst *[nBar][maxN]uint16, rem []byte) []byte {
	n := p.n
	if n <= 0 || n > maxN {
		return rem
	}
	rowBytes := 2 * n
	for m := range nBar {
		if len(rem) < rowBytes {
			break
		}
		sampleNoise(p, dst[m][:n], rem[:rowBytes])
		rem = rem[rowBytes:]
	}
	return rem
}

func packSTMatrix(dst []byte, sT *[nBar][maxN]uint16, n int) []byte {
	if n <= 0 || n > maxN {
		return dst
	}
	for m := range nBar {
		for j := range n {
			if len(dst) < 2 {
				return dst
			}
			binary.LittleEndian.PutUint16(dst[:2], sT[m][j])
			dst = dst[2:]
		}
	}
	return dst
}

func unpackSTMatrix(dst *[nBar][maxN]uint16, src []byte, n int) ([]byte, bool) {
	if n <= 0 || n > maxN {
		return nil, false
	}
	rem := src
	for m := range nBar {
		for j := range n {
			if len(rem) < 2 {
				return nil, false
			}
			dst[m][j] = binary.LittleEndian.Uint16(rem[:2])
			rem = rem[2:]
		}
	}
	return rem, true
}

type ctMatPair struct {
	bp      *[nBar][maxN]uint16
	bpCheck *[nBar][maxN]uint16
	cMat    *[nBar * nBar]uint16
	cCheck  *[nBar * nBar]uint16
}

func ctEqualMatrices(m ctMatPair, n int) uint8 {
	if n <= 0 || n > maxN {
		return 0
	}
	eq := ctEqualU16(m.cMat[:], m.cCheck[:])
	for r := range nBar {
		eq &= ctEqualU16(m.bp[r][:n], m.bpCheck[r][:n])
	}
	return eq
}
