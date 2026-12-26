package mlkem

import (
	"gosuda.org/pqc/internal/keccak"
	"gosuda.org/pqc/internal/subtleext"
)

func sampleNTT(rho *[32]byte, col, row uint8) poly {
	var out poly
	var seed [34]byte
	copy(seed[:32], rho[:])
	seed[32] = col
	seed[33] = row

	xof := keccak.NewSHAKE128()
	xof.Write(seed[:])
	var buf [keccak.RateSHAKE128]byte
	j := 0
	for j < 256 {
		xof.Read(buf[:])
		j = parseNTTBlock(&out, j, &buf)
	}
	return out
}

func parseNTTBlock(out *poly, j int, buf *[keccak.RateSHAKE128]byte) int {
	for off := 0; off < 168 && uint(j) < 256; off += 3 {
		b0, b1, b2 := uint16(buf[off]), uint16(buf[off+1]), uint16(buf[off+2])
		d1 := b0 | ((b1 & 0x0F) << 8)
		d2 := (b1 >> 4) | (b2 << 4)
		if d1 < 3329 {
			out[uint(j)] = int16(d1)
			j++
		}
		if d2 < 3329 && uint(j) < 256 {
			out[uint(j)] = int16(d2)
			j++
		}
	}
	return j
}

func sampleNTT4x(rho *[32]byte, cols, rows [4]uint8, out *[4]poly) {
	var seeds [4][34]byte
	for lane := 0; lane < 4; {
		copy(seeds[lane][:32], rho[:])
		seeds[lane][32] = cols[lane]
		seeds[lane][33] = rows[lane]
		lane++
	}
	var xof keccak.Sponge4x
	xof.InitSHAKE128x4(seeds[0][:], seeds[1][:], seeds[2][:], seeds[3][:])
	var bufs [4][keccak.RateSHAKE128]byte
	var counts [4]uint16
	for counts[0] < 256 || counts[1] < 256 || counts[2] < 256 || counts[3] < 256 {
		xof.SqueezeBlocks(bufs[0][:], bufs[1][:], bufs[2][:], bufs[3][:])
		for lane := 0; lane < 4; {
			if counts[lane] < 256 {
				counts[lane] = uint16(parseNTTBlock(&out[lane], int(counts[lane]), &bufs[lane])) //nolint:gosec // <= 256
			}
			lane++
		}
	}
}

type matBatch struct {
	cols, rows [4]uint8
	outR, outC [4]uint8
	pending    uint8
}

func (mb *matBatch) push(r, c int, transpose bool) {
	p := mb.pending & 3
	mb.outR[p] = uint8(r & 3)
	mb.outC[p] = uint8(c & 3)
	if transpose {
		mb.cols[p] = uint8(r & 3)
		mb.rows[p] = uint8(c & 3)
	} else {
		mb.cols[p] = uint8(c & 3)
		mb.rows[p] = uint8(r & 3)
	}
	mb.pending++
}

func (mb *matBatch) flush4(rho *[32]byte, mat *[maxK][maxK]poly) {
	var batch [4]poly
	sampleNTT4x(rho, mb.cols, mb.rows, &batch)
	for lane := 0; lane < 4; {
		mat[mb.outR[lane]&3][mb.outC[lane]&3] = batch[lane]
		lane++
	}
	mb.pending = 0
}

func prfCBD(sigma *[32]byte, nonce uint8, eta int) poly {
	var in [33]byte
	copy(in[:32], sigma[:])
	in[32] = nonce
	var buf [192]byte
	var out poly
	if eta == 3 {
		keccak.SumSHAKE256(buf[:192], in[:])
		out = sampleCBD3(&buf)
	} else {
		keccak.SumSHAKE256(buf[:128], in[:])
		out = sampleCBD2(&buf)
	}
	subtleext.ClearBytes(in[:])
	subtleext.ClearBytes(buf[:])
	return out
}

func sampleCBD2(buf *[192]byte) poly {
	var out poly
	for i := 0; i < 32; {
		b := buf[4*i : 4*i+4]
		t := uint32(b[0]) | uint32(b[1])<<8 | uint32(b[2])<<16 | uint32(b[3])<<24
		d := (t & 0x55555555) + ((t >> 1) & 0x55555555)
		for j := 0; j < 8; {
			a := int16((d >> uint(4*j)) & 3)
			c := int16((d >> uint(4*j+2)) & 3)
			out[8*i+j] = a - c
			j++
		}
		i++
	}
	return out
}

func sampleCBD3(buf *[192]byte) poly {
	var out poly
	for i := 0; i < 64; {
		b := buf[3*i : 3*i+3]
		t := uint32(b[0]) | uint32(b[1])<<8 | uint32(b[2])<<16
		d := (t & 0x00249249) + ((t >> 1) & 0x00249249) + ((t >> 2) & 0x00249249)
		for j := 0; j < 4; {
			a := int16((d >> uint(6*j)) & 7)
			c := int16((d >> uint(6*j+3)) & 7)
			out[4*i+j] = a - c
			j++
		}
		i++
	}
	return out
}
